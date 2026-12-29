import Dogma.Quotation



set_option autoImplicit false
namespace Dogma.Currency

inductive PaymentKind where | currency | document
  deriving Repr, DecidableEq
inductive PermissionSource where | law | underLaw
  deriving Repr, DecidableEq
structure Permit where
  source : PermissionSource
  kind : PaymentKind
  foreignId : Nat
  event : Key
  situation : Evidence
  procedure : Evidence
  conditions : Evidence
  deriving Repr, DecidableEq

def permission (q : Permit) (id e : Nat) (kind : PaymentKind) :=
  if q.foreignId != id || q.event != e || q.kind != kind then Evidence.unknown
  else if q.situation == .conflict || q.procedure == .conflict || q.conditions == .conflict
    then .conflict
  else if q.situation == .no || q.procedure == .no || q.conditions == .no then .no
  else if q.situation == .yes && q.procedure == .yes && q.conditions == .yes then .yes
  else .unknown

def Permitted (q : Permit) (id e : Nat) (k : PaymentKind) :=
  q.foreignId = id ∧ q.event = e ∧ q.kind = k ∧
    q.situation = .yes ∧ q.procedure = .yes ∧ q.conditions = .yes

theorem permitted_iff (q : Permit) (id e : Nat) (k : PaymentKind) :
    permission q id e k = .yes ↔ Permitted q id e k := by
  unfold permission Permitted
  split
  · next h => simp [ne_eq] at h; exact ⟨(fun u => by cases u),fun z =>
      False.elim (by simp [z.1,z.2.1,z.2.2.1] at h)⟩
  · next h =>
    have g : q.foreignId = id ∧ q.event = e ∧ q.kind = k := by simpa [and_assoc] using h
    simp only [g.1,g.2.1,g.2.2,true_and]
    cases q.situation <;> cases q.procedure <;> cases q.conditions <;> decide

inductive ClauseKind where
  | domestic
  | equivalent (basis : Unit) (law terms : Clause)
  | effective (foreignId : Nat) (mode : PaymentKind)
  deriving Repr, DecidableEq

inductive Medium where | rubles | fx (foreignId : Nat)
  deriving Repr, DecidableEq

def denomination : ClauseKind → Option Unit
  | .domestic => none
  | .equivalent u _ _ => some u
  | .effective x _ => some (.foreign x)

def dueIn : ClauseKind → Medium
  | .domestic | .equivalent .. => .rubles
  | .effective x _ => .fx x

theorem difference (a : ClauseKind) : dueIn a = .rubles ↔
    a = .domestic ∨ ∃ u l t, a = .equivalent u l t := by cases a <;> simp [dueIn]

theorem measured (a : ClauseKind) (u : Unit) : denomination a = some u ↔
    (∃ l t, a = .equivalent u l t) ∨ (∃ x k, a = .effective x k ∧ u = .foreign x) := by
  cases a <;> simp [denomination,eq_comm]

structure Case where
  key : Key
  deal : Deal
  debtor : Person
  creditor : Person
  ticket : Key
  time : Moment
  n : Nat
  clause : ClauseKind
  permit : Permit
  deriving Repr, DecidableEq

inductive Reading where | inRussia | clauseOnly
  deriving Repr, DecidableEq

inductive Answer where
  | closed
  | domestic (amount : Nat)
  | indexed (k : Fixing) (rate : Scale) (rubles : Nat)
  | effective (id : Nat) (kind : PaymentKind) (amount : Nat)
  | quotationMissing
  | restricted (status : Evidence)
  deriving Repr, DecidableEq

def calculate (r : Reading) (i : Interpretation) (t : Table) (c : Case) : Answer :=
  if c.n == 0 then .closed
  else match c.clause with
  | .domestic => .domestic c.n
  | .equivalent u l a =>
    match quote i u c.time.day c.n l a t with
    | some (k,s,x) => .indexed k s x
    | none => .quotationMissing
  | .effective x f =>
    let mode := permission c.permit x c.ticket f
    if r == .clauseOnly || mode == .yes then .effective x f c.n else .restricted mode

theorem ordinary_iff (r : Reading) (i : Interpretation) (t : Table) (c : Case) (x : Nat) :
    calculate r i t c = .domestic x ↔ c.clause = .domestic ∧ 0 < c.n ∧ x = c.n := by
  unfold calculate
  split
  · next h => simp at h; simp [h]
  · next h =>
    simp at h
    cases c.clause <;> simp [h,Nat.pos_iff_ne_zero]
    · exact eq_comm
    all_goals split <;> simp

theorem indexed_iff (r : Reading) (i : Interpretation) (t : Table) (c : Case)
    (k : Fixing) (s : Scale) (x : Nat) :
    calculate r i t c = .indexed k s x ↔ 0 < c.n ∧
      ∃ u l a, c.clause = .equivalent u l a ∧ Exchange i u c.time.day c.n l a t k s x := by
  unfold calculate
  cases c.clause <;> simp only [← quote_iff] <;> split
  all_goals rename_i g
  all_goals simp [Nat.pos_iff_ne_zero] at g
  all_goals simp [Nat.pos_iff_ne_zero,g]
  · split
    · next k' s' x' h =>
      simp only [Answer.indexed.injEq]
      constructor
      · rintro ⟨rfl,rfl,rfl⟩; exact ⟨_,_,_,⟨rfl,rfl,rfl⟩,h⟩
      · rintro ⟨_,_,_,⟨rfl,rfl,rfl⟩,z⟩; rw [h] at z; cases z; exact ⟨rfl,rfl,rfl⟩
    · next h =>
      simp [h]
  · split <;> simp

theorem effective_iff (r : Reading) (i : Interpretation) (t : Table) (c : Case)
    (x : Nat) (f : PaymentKind) (n : Nat) :
    calculate r i t c = .effective x f n ↔ c.clause = .effective x f ∧
    0 < c.n ∧ c.n = n ∧ (r = .clauseOnly ∨ Permitted c.permit x c.ticket f) := by
  unfold calculate
  simp only [← permitted_iff]
  cases c.clause <;> split
  all_goals rename_i g
  all_goals simp [Nat.pos_iff_ne_zero] at g
  all_goals simp [Nat.pos_iff_ne_zero,g]
  · split <;> simp
  · split
    · next h =>
      constructor
      · rintro ⟨rfl,rfl,rfl⟩; exact ⟨⟨rfl,rfl⟩,rfl,h⟩
      · rintro ⟨⟨rfl,rfl⟩,rfl,_⟩; rfl
    · next h =>
      constructor
      · intro u; cases u
      · rintro ⟨⟨rfl,rfl⟩,_,u⟩; exact False.elim (h u)

def object : Medium → Object
  | .rubles => .money 1
  | .fx id => .money (id+2)

def owed (c : Case) (n : Nat) : Bond :=
  ⟨c.key,c.deal,c.key,.agreement,c.debtor,c.creditor,.doAct,object (dueIn c.clause),n⟩


def amount : Answer → Option Nat
  | .domestic n | .indexed _ _ n | .effective _ _ n => some n
  | _ => none

def settlement (i : Interpretation) (t : Table) (c : Case) (e : Item Delivery) :=
  (amount (calculate .inRussia i t c)).bind fun n =>
    if e.time == c.time && e.uid == c.ticket && (owed c n).direct e then
      some (settle n e.what.units)
    else none

theorem event_iff (i : Interpretation) (t : Table) (c : Case) (e : Item Delivery) (a : Account) :
    settlement i t c e = some a ↔ ∃ n, amount (calculate .inRussia i t c) = some n ∧
      e.time = c.time ∧ e.uid = c.ticket ∧ Qualifies (owed c n) e ∧ Balances n e.what.units a := by
  simp only [settlement,Option.bind_eq_some,← settle_iff,← direct_iff]
  constructor
  · rintro ⟨n,h,m⟩
    split at m
    · next u =>
      simp only [Bool.and_eq_true,beq_iff_eq] at u
      exact ⟨n,h,u.1.1,u.1.2,u.2,Option.some.inj m⟩
    · cases m
  · rintro ⟨n,h,f,k,d,rfl⟩
    exact ⟨n,h,by simp [f,k,d]⟩

end Dogma.Currency
