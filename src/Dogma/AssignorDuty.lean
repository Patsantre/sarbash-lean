import Dogma.CessionConduct



set_option autoImplicit false
namespace Dogma.Cession.AssignorDuty
open Warranty.Behaviour

structure Sale where
  right : Right
  move : Move
  terms : Bargain
  permitted : Bool
  deriving Repr, DecidableEq

def Sale.event (a : Sale) (proof : Option Moment) : Event :=
  ⟨a.move,.agreement a.terms,proof⟩


def Sale.passed (a : Sale) :=
  change a.right (a.event (some a.move.date)) a.move.date a.permitted

def Assigned (a : Sale) (s : Share) :=
  Matches a.right a.move ∧ 0 < a.right.b.units ∧ a.right.char = .ordinary ∧
  Trigger a.right a.move (.agreement a.terms) ∧
  0 < min a.right.b.units a.terms.quantity ∧ a.permitted = true ∧
  Split a.right a.move (min a.right.b.units a.terms.quantity) s

theorem passed_iff (a s) : Sale.passed a = some s ↔ Assigned a s := by
  simp [Sale.passed, change_iff, Change, Sale.event, Moment.through, Assigned, count]

structure Order where
  move : Move
  share : Share
  deriving Repr, DecidableEq



def Order.bond (o : Order) (id : Key) : Bond :=
  ⟨id,o.move.deal,o.move.id,.assignment,o.move.old,o.move.next,
   .abstain,.right o.move.key,1⟩

def duty (a : Sale) (cut : Moment) : Option Order :=
  if a.move.date.through cut then a.passed.bind fun s => some (Order.mk a.move s) else none

theorem duty_iff (a cut o) : duty a cut = some o ↔
    a.move.date.through cut = true ∧ o.move = a.move ∧ Assigned a o.share := by
  cases o
  cases h : a.move.date.through cut <;> cases w : a.passed <;>
    simp [duty,h,w,← passed_iff,eq_comm]

def Active (a : Sale) (cut : Moment) := ∃ o, duty a cut = some o

theorem active_iff (a cut) : Active a cut ↔
    a.move.date.through cut = true ∧ ∃ s, Assigned a s := by
  constructor
  · rintro ⟨o,h⟩
    obtain ⟨t,_,k⟩ := (duty_iff ..).mp h
    exact ⟨t,o.share,k⟩
  · rintro ⟨t,s,h⟩
    exact ⟨⟨a.move,s⟩,(duty_iff ..).mpr ⟨t,rfl,h⟩⟩



theorem take_iff {a t o} (h : duty a t = some o) (b : Bool) :
    duty {a with terms := {a.terms with willTake := b}} t = some o ↔ b = true := by
  rw [duty_iff] at h ⊢
  obtain ⟨i,e,g,n,z,⟨l,r,f,_⟩,p,k,v⟩ := h
  exact ⟨fun w => w.2.2.2.2.2.1.2.2.2,
    fun w => ⟨i,e,g,n,z,⟨l,r,f,w⟩,p,k,v⟩⟩

theorem obligation {a t o} (h : duty a t = some o) (id : Key) :
    Owes (o.bond id) a.move.old a.move.next .abstain (.right a.move.key) 1 ∧
    (o.bond id).source = a.move.id ∧ (o.bond id).deal = a.move.deal ∧
    o.share.atDate = a.move.date ∧ o.share.acquired.b.creditor = a.move.next ∧
    o.share.acquired.b.key = a.move.key ∧ o.share.acquired.b.debtor = a.move.debtor ∧
    0 < o.share.acquired.b.units := by
  obtain ⟨_,e,k,_,_,_,p,_,_,b,_,d⟩ := (duty_iff ..).mp h
  rw [b]
  simp [Owes,Order.bond,e,d,k.2.1,k.2.2.1,p]

theorem onward {a t o} (h : duty a t = some o) {u : Moment}
    (l : t.through u = true) : duty a u = some o := by
  obtain ⟨i,e,s⟩ := (duty_iff ..).mp h
  refine (duty_iff ..).mpr ⟨?_,e,s⟩
  simp only [Moment.through_iff] at *
  omega



def shown (a : Sale) (proof : Option Moment) (cut seen : Moment) :=
  if a.move.date.through cut && cut.through seen then
    (change a.right (a.event proof) seen a.permitted).bind fun s => some (Order.mk a.move s)
  else none

theorem shown_iff (a proof cut seen o) : shown a proof cut seen = some o ↔
    duty a cut = some o ∧ cut.through seen = true ∧
    ∃ d, proof = some d ∧ a.move.date.through d = true ∧ d.through seen = true := by
  rw [duty_iff,shown]
  split
  · rename_i ok
    obtain ⟨i,j⟩ := (Bool.and_eq_true ..).mp ok
    have w : a.move.date.through seen = true := by
      simp only [Moment.through_iff] at *
      omega
    simp only [Option.bind_eq_some,Option.some.injEq,change_iff,Change,Sale.event,count,Assigned]
    constructor
    · rintro ⟨s,⟨known,_,k⟩,rfl⟩
      exact ⟨⟨i,rfl,k⟩,j,known⟩
    · rintro ⟨⟨_,e,k⟩,_,known⟩
      exact ⟨o.share,⟨known,w,k⟩,by rw [←e]⟩
  · rename_i no
    exact ⟨by simp,fun h => False.elim (no ((Bool.and_eq_true ..).mpr ⟨h.1.1,h.2.1⟩))⟩

theorem shown_later {a proof cut seen o} (h : shown a proof cut seen = some o)
    {u v : Moment} (i : cut.through u = true) (j : seen.through v = true)
    (k : u.through v = true) : shown a proof u v = some o := by
  obtain ⟨d,_,x,e,t,s⟩ := (shown_iff ..).mp h
  refine (shown_iff ..).mpr ⟨onward d i,k,x,e,t,?_⟩
  simp only [Moment.through_iff] at *
  omega



structure Conduct where
  key : Key
  actor : Person
  debtor : Person
  action : Key
  deriving Repr, DecidableEq

abbrev Act := Item Conduct

def act (x : EvidenceOfAction) : Act :=
  ⟨x.id,x.deal,x.time,⟨x.key,x.actor,x.debtor,x.action⟩⟩

def concerns (m : Move) (x : Act) :=
  x.uid != m.id && x.deal == m.deal && x.what.key == m.key &&
  x.what.actor == m.old && x.what.debtor == m.debtor

def Own (m : Move) (x : Act) :=
  x.uid ≠ m.id ∧ x.deal = m.deal ∧ x.what.key = m.key ∧
  x.what.actor = m.old ∧ x.what.debtor = m.debtor

theorem own_iff (m x) : concerns m x = true ↔ Own m x := by
  simp [concerns,Own,and_assoc]



def capable (m : Move) (rs : List Risk) (x : Act) :=
  rs.any fun r => r.move == m && x.what.action == r.action

def Capable (m : Move) (rs : List Risk) (x : Act) :=
  ∃ r ∈ rs, r.move = m ∧ x.what.action = r.action

theorem capable_iff (m rs x) : capable m rs x = true ↔ Capable m rs x := by
  simp [capable,Capable,List.any_eq_true]

def covers (o : Order) (rs : List Risk) (x : Act) :=
  concerns o.move x && capable o.move rs x

inductive Phase where
  | past | simultaneous | future
  deriving Repr, DecidableEq

def phase (m : Move) (x : Act) : Phase :=
  if x.time.earlier m.date then .past
  else if x.time = m.date then .simultaneous else .future

def InPhase (m : Move) (x : Act) : Phase → Prop
  | .past => x.time.earlier m.date = true
  | .simultaneous => x.time = m.date
  | .future => m.date.earlier x.time = true

theorem phase_iff (m x p) : phase m x = p ↔ InPhase m x p := by
  have eq : x.time = m.date ↔ x.time.day = m.date.day ∧ x.time.pos = m.date.pos := by
    cases x.time; cases m.date; simp
  cases p <;> simp only [phase,InPhase,Moment.before_iff,eq] <;>
    (repeat' split) <;> simp_all <;> omega



def forbidden (a : Sale) (rs : List Risk) (x : Act) :=
  a.passed.any fun s => a.move.date.earlier x.time && covers ⟨a.move,s⟩ rs x

theorem forbidden_iff (a rs x) : forbidden a rs x = true ↔
    (∃ s, Assigned a s) ∧ a.move.date.earlier x.time = true ∧
    Own a.move x ∧ Capable a.move rs x := by
  cases h : a.passed <;>
    simp [forbidden,h,Option.any,covers,own_iff,capable_iff,← passed_iff,and_assoc]


theorem content_iff {a t o} (h : duty a t = some o) (rs x) :
    forbidden a rs x = true ↔ o.move.date.earlier x.time = true ∧ covers o rs x = true := by
  obtain ⟨_,e,k⟩ := (duty_iff ..).mp h
  have g : ∃ s, Assigned a s := ⟨_,k⟩
  simp [forbidden_iff,g,covers,own_iff,capable_iff,e]



def fault (a : Sale) (rs : List Risk) (cut : Moment) (x : Act) :=
  (duty a cut).any fun o => x.time.through cut && covers o rs x

theorem fault_iff (a rs cut x) : fault a rs cut x = true ↔
    Active a cut ∧ x.time.through cut = true ∧ Own a.move x ∧ Capable a.move rs x := by
  cases h : duty a cut with
  | none => simp [fault,h,Active,Option.any]
  | some o =>
    have e := ((duty_iff ..).mp h).2.1
    simp [fault,h,Active,Option.any,covers,e,own_iff,capable_iff,and_assoc]

theorem prospective_iff (a rs cut x) :
    (fault a rs cut x = true ∧ phase a.move x = .future) ↔
    forbidden a rs x = true ∧ x.time.through cut = true := by
  rw [fault_iff,active_iff,phase_iff,forbidden_iff]
  simp only [InPhase]
  constructor
  · rintro ⟨⟨⟨_,s⟩,t,f,g⟩,l⟩
    exact ⟨⟨s,l,f,g⟩,t⟩
  · rintro ⟨⟨s,l,f,g⟩,t⟩
    refine ⟨⟨⟨?_,s⟩,t,f,g⟩,l⟩
    simp only [Moment.through_iff,Moment.before_iff] at *
    omega

def broken (a : Sale) (rs : List Risk) (cut : Moment) (xs : List Act) :=
  xs.any (fault a rs cut)

theorem broken_iff (a rs cut xs) : broken a rs cut xs = true ↔
    Active a cut ∧ ∃ x ∈ xs, x.time.through cut = true ∧ Own a.move x ∧ Capable a.move rs x := by
  simp only [broken,List.any_eq_true,fault_iff]
  constructor
  · rintro ⟨x,i,h,j⟩
    exact ⟨h,x,i,j⟩
  · rintro ⟨h,x,i,j⟩
    exact ⟨x,i,h,j⟩



theorem add_rule_iff (a rs r t xs) :
    (broken a (r :: rs) t xs = true ∧ broken a rs t xs = false) ↔
    broken a rs t xs = false ∧ Active a t ∧ r.move = a.move ∧
    ∃ x ∈ xs, x.time.through t = true ∧ Own a.move x ∧ x.what.action = r.action := by
  constructor
  · rintro ⟨yes,no⟩
    obtain ⟨d,x,i,l,f,y,j,e,g⟩ := (broken_iff ..).mp yes
    rcases List.mem_cons.mp j with rfl | k
    · exact ⟨no,d,e,x,i,l,f,g⟩
    · exact False.elim (Bool.false_ne_true (no.symm.trans
        ((broken_iff ..).mpr ⟨d,x,i,l,f,y,k,e,g⟩)))
  · rintro ⟨no,d,e,x,i,l,f,g⟩
    exact ⟨(broken_iff ..).mpr ⟨d,x,i,l,f,r,by simp,e,g⟩,no⟩



theorem replace_one (a rs t pre post x y) :
    (broken a rs t (pre ++ x :: post) = true ∧ broken a rs t (pre ++ y :: post) = false) ↔
    broken a rs t (pre ++ post) = false ∧ fault a rs t x = true ∧ fault a rs t y = false := by
  have ap (l r : List Act) : (l ++ r).any (fault a rs t) =
      (l.any (fault a rs t) || r.any (fault a rs t)) := by
    induction l with
    | nil => rfl
    | cons y l ih => simp [List.any_cons,ih,Bool.or_assoc]
  simp only [broken,ap,List.any_cons]
  cases pre.any (fault a rs t) <;> cases post.any (fault a rs t) <;>
    cases fault a rs t x <;> cases fault a rs t y <;> decide

end Dogma.Cession.AssignorDuty
