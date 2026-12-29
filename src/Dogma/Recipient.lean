import Dogma.Performance



set_option autoImplicit false
namespace Dogma.Recipient

inductive Capacity where
  | valid
  | revoked (knows shouldKnow shown : Bool)
  | period (since stop : Moment)
  | forged
  | none
  deriving DecidableEq, Repr

inductive Reading where | author | requireDisplay
  deriving DecidableEq, Repr

structure Mandate where
  who : Person
  byWhom : Person
  which : Key
  deal : Deal
  capacity : Capacity
  deriving DecidableEq, Repr

def protectedBy : Reading → Capacity → Bool
  | _, .valid => true
  | v, .revoked k must shown => !k && !must && (v == .author || shown)
  | _, _ => false

def Safeguard (v : Reading) (m : Capacity) :=
  m = .valid ∨ ∃ seen, m = .revoked false false seen ∧ (v = .author ∨ seen = true)

theorem agent_iff (v : Reading) (m : Capacity) :
    protectedBy v m = true ↔ Safeguard v m := by
  cases m <;> simp [protectedBy,Safeguard,and_assoc]

def empowered (v : Reading) (m : Mandate) (b : Bond) (p : Person) :=
  m.who == p && m.byWhom == b.creditor && m.which == b.key && m.deal == b.deal &&
    protectedBy v m.capacity

structure Substitution where
  deal : Deal
  which : Key
  fromParty : Person
  toParty : Person
  changed : Moment
  notice : Option Moment
  deriving DecidableEq, Repr



def beforeNotice (e : Moment) : Option Moment → Bool
  | none => true
  | some n => e.earlier n

theorem before_iff (e : Moment) (n : Option Moment) :
    beforeNotice e n = true ↔ ∀ a, n = some a → e.earlier a = true := by
  cases n <;> simp [beforeNotice]

def old (s : Substitution) (b : Bond) (p : Person) (t : Moment) :=
  s.deal == b.deal && s.which == b.key && s.fromParty == p && s.toParty == b.creditor &&
  s.changed.through t && beforeNotice t s.notice

def Former (s : Substitution) (b : Bond) (p : Person) (t : Moment) :=
  s.deal = b.deal ∧ s.which = b.key ∧ s.fromParty = p ∧ s.toParty = b.creditor ∧
  s.changed.through t = true ∧ ∀ a, s.notice = some a → t.earlier a = true

theorem former_iff (s : Substitution) (b : Bond) (p : Person) (t : Moment) :
    old s b p t = true ↔ Former s b p t := by
  simp [old,Former,before_iff,and_assoc]

structure File where
  bond : Bond
  mandates : List Mandate
  transfers : List Substitution
  careful : Bool
  deriving Repr, DecidableEq



def Capacity.onDate (t : Moment) : Capacity → Capacity
  | .period start stop => if start.through t && t.earlier stop then .valid else .none
  | c => c

theorem period_iff (t start stop) :
    Capacity.onDate t (.period start stop) = .valid ↔
      start.through t = true ∧ t.earlier stop = true := by
  simp [Capacity.onDate]

def atSource (v : Reading) (f : File) (x : Item Delivery) :=
  x.what.recipient == f.bond.creditor ||
  f.mandates.any (fun m => empowered v {m with capacity:=m.capacity.onDate x.time} f.bond x.what.recipient) ||
  f.transfers.any (fun t => old t f.bond x.what.recipient x.time)

def Protected (v : Reading) (f : File) (x : Item Delivery) :=
  x.what.recipient = f.bond.creditor ∨
  (∃ m ∈ f.mandates, m.who = x.what.recipient ∧ m.byWhom = f.bond.creditor ∧
    m.which = f.bond.key ∧ m.deal = f.bond.deal ∧ Safeguard v (m.capacity.onDate x.time)) ∨
  ∃ t ∈ f.transfers, Former t f.bond x.what.recipient x.time

theorem source_iff (v : Reading) (f : File) (x : Item Delivery) :
    atSource v f x = true ↔ Protected v f x := by
  simp [atSource,Protected,empowered,List.any_eq_true,agent_iff,former_iff,and_assoc,or_assoc]

theorem scrutiny (v : Reading) (f : File) (x : Item Delivery) (c : Bool) :
    atSource v {f with careful:=c} x = atSource v f x := rfl

def towards (f : File) (x : Item Delivery) : Bond :=
  {f.bond with creditor:=x.what.recipient}



def onwards (f : File) (x : Item Delivery) : Bond :=
  {f.bond with debtor:=x.what.recipient,key:=x.uid,units:=x.what.units}




def arrives (f : File) (y : Item Delivery) :=
  y.what.recipient == f.bond.creditor ||
    f.mandates.any (fun m => m.who == y.what.recipient && m.byWhom == f.bond.creditor &&
      m.which == f.bond.key && m.deal == f.bond.deal && m.capacity.onDate y.time == .valid)

def Attained (f : File) (y : Item Delivery) :=
  y.what.recipient = f.bond.creditor ∨ ∃ m ∈ f.mandates,
    m.who = y.what.recipient ∧ m.byWhom = f.bond.creditor ∧ m.which = f.bond.key ∧
    m.deal = f.bond.deal ∧ m.capacity.onDate y.time = .valid

theorem arrives_iff (f y) : arrives f y = true ↔ Attained f y := by
  simp [arrives,Attained,List.any_eq_true,and_assoc]

def sentOut (f : File) (x y : Item Delivery) (t : Moment) : Bool :=
  y.time.through t && x.what.recipient != y.what.recipient &&
    ({onwards f x with creditor:=y.what.recipient} : Bond).direct y

def Spent (f : File) (x y : Item Delivery) (t : Moment) :=
  y.time.through t = true ∧ x.what.recipient ≠ y.what.recipient ∧
    Qualifies {onwards f x with creditor:=y.what.recipient} y

theorem sent_iff (f x y t) : sentOut f x y t = true ↔ Spent f x y t := by
  simp [sentOut,Spent,direct_iff,and_assoc]

def flow (f : File) (x : Item Delivery) (t : Moment) (accept : Item Delivery → Bool) :
    List (Item Delivery) → Nat
  | [] => 0
  | y :: ys => (if sentOut f x y t = true ∧ accept y = true then y.what.units else 0) + flow f x t accept ys

inductive Tally (f : File) (x : Item Delivery) (t : Moment) (qual : Item Delivery → Prop) :
    List (Item Delivery) → Nat → Prop
  | start : Tally f x t qual [] 0
  | take {y ys n} (rest : Tally f x t qual ys n) (h : Spent f x y t ∧ qual y) :
      Tally f x t qual (y :: ys) (y.what.units + n)
  | skip {y ys n} (rest : Tally f x t qual ys n) (h : ¬ (Spent f x y t ∧ qual y)) :
      Tally f x t qual (y :: ys) n

theorem flow_iff (f x t accept qual)
    (right : ∀ y, accept y = true ↔ qual y) (ys n) :
    flow f x t accept ys = n ↔ Tally f x t qual ys n := by
  constructor
  · rintro rfl
    induction ys with
    | nil => exact .start
    | cons y ys ih =>
      simp only [flow,Bool.and_eq_true,sent_iff,right]
      split
      · next h => exact .take ih (by simpa only [sent_iff,right] using h)
      · next h => rw [Nat.zero_add]; exact .skip ih (by simpa only [sent_iff,right] using h)
  · intro h
    induction h with
    | start => rfl
    | take _ h ih => rw [← sent_iff,← right] at h; rw [flow,if_pos h,ih]
    | skip _ h ih => rw [← sent_iff,← right] at h; rw [flow,if_neg h,ih,Nat.zero_add]

theorem within (f x t ys) :
    flow f x t (arrives f) ys ≤ flow f x t (fun _ => true) ys := by
  induction ys with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
    cases h : sentOut f x y t <;> cases g : arrives f y <;> simp [flow,h,g] <;> omega

def routed (v : Reading) (f : File) (x : Item Delivery)
    (later : List (Item Delivery)) (t : Moment) : Option Account :=
  let out := flow f x t (fun _ => true) later
  let n := flow f x t (arrives f) later
  if (towards f x).direct x && Trace.ordered (x::later) && decide (out ≤ x.what.units) then
    if x.time.through t then
      some (settle f.bond.units (if atSource v f x then x.what.units else n))
    else some (settle f.bond.units 0)
  else none

def Accounted (v : Reading) (f : File) (x : Item Delivery)
    (ys : List (Item Delivery)) (t : Moment) (a : Account) :=
  Qualifies (towards f x) x ∧ Trace.Admissible (x::ys) ∧
  (∃ out, Tally f x t (fun _ => True) ys out ∧ out ≤ x.what.units) ∧
  ∃ n, Tally f x t (Attained f) ys n ∧
    (x.time.through t = false → Balances f.bond.units 0 a) ∧
    (x.time.through t = true → ((Protected v f x → Balances f.bond.units x.what.units a) ∧
      (¬Protected v f x → Balances f.bond.units n a)))

theorem routed_iff (v : Reading) (f : File) (x : Item Delivery)
    (ys : List (Item Delivery)) (t : Moment) (a : Account) :
    routed v f x ys t = some a ↔ Accounted v f x ys t a := by
  have left := flow_iff f x t (fun _ => true) (fun _ => True) (by simp) ys
  have right := flow_iff f x t (arrives f) (Attained f) (arrives_iff f) ys
  have elim (z : Nat) (p : Nat → Prop) : (∃ y, z = y ∧ p y) ↔ p z :=
    ⟨fun ⟨_,h,k⟩ => h.symm ▸ k,fun h => ⟨_,rfl,h⟩⟩
  simp only [routed,Accounted,← left,← right,elim,← settle_iff,← source_iff]
  split
  · next h =>
    simp only [Bool.and_eq_true,direct_iff,Trace.ordered_iff,decide_eq_true_eq] at h
    cases x.time.through t <;> cases atSource v f x <;> simp [h.1.1,h.1.2,h.2]
  · next h =>
    simp only [Bool.and_eq_true,direct_iff,Trace.ordered_iff,decide_eq_true_eq] at h
    exact ⟨(fun hh => by cases hh),fun ⟨q,g,r,_⟩ => False.elim (h ⟨⟨q,g⟩,r⟩)⟩

theorem noDuplicate (v f x ys t a) (h : routed v f x ys t = some a) :
    a.credited + a.extra ≤ x.what.units := by
  obtain ⟨_,_,⟨out,d,le⟩,n,r,early,later⟩ := (routed_iff ..).mp h
  have bound := within f x t ys
  rw [(flow_iff f x t _ _ (arrives_iff f) ys _).mpr r,
      (flow_iff f x t (fun _ => true) (fun _ => True) (by simp) ys _).mpr d] at bound
  cases g : x.time.through t with
  | false => rw [(early g).2.1]; exact Nat.zero_le _
  | true =>
    by_cases k : Protected v f x
    · rw [((later g).1 k).2.1]; exact Nat.le_refl _
    · rw [((later g).2 k).2.1]; exact Nat.le_trans bound le

def debt : Bond := ⟨7,3,4,.agreement,10,20,.doAct,.money 1,100⟩
def paid (toWhom : Person) : Item Delivery := ⟨71,3,⟨4,1⟩,⟨7,10,toWhom,.money 1,100⟩⟩
def agency (who : Person) (status : Capacity) : File :=
  ⟨debt,[⟨who,20,7,3,status⟩],[],true⟩
def remits (p : Person) : List (Item Delivery) :=
  [⟨72,3,⟨6,1⟩,⟨71,p,20,.money 1,30⟩⟩,⟨73,3,⟨8,1⟩,⟨71,p,20,.money 1,70⟩⟩]
def remaining (v : Reading) (p : Person) (status : Capacity) (d : Nat) :=
  (routed v (agency p status) (paid p) (if p = 20 then [] else remits p) ⟨d,9⟩).map (·.openAmount)

theorem badPaper :
    remaining .author 99 .forged 4 = some 100 ∧
    remaining .author 99 .valid 4 = some 0 ∧
    remaining .author 99 .forged 6 = some 70 ∧
    remaining .author 99 .forged 8 = some 0 ∧
    remaining .author 99 .valid 8 = some 0 ∧
    routed .author (agency 99 .valid) (paid 99) (remits 99) ⟨8,9⟩ =
      some ⟨100,0,0⟩ ∧
    routed .author (agency 99 .forged) (paid 99) (remits 98) ⟨8,9⟩ =
      some ⟨0,100,0⟩ ∧
    routed .author (agency 99 .valid) (paid 98) [] ⟨4,9⟩ = some ⟨0,100,0⟩ := by decide

theorem otherDebt :
    routed .author {agency 99 .valid with mandates:=[⟨99,20,8,3,.valid⟩]}
      (paid 99) [] ⟨4,1⟩ = some ⟨0,100,0⟩ ∧
    routed .author (agency 99 .forged) (paid 99)
      [⟨72,3,⟨6,1⟩,⟨75,99,20,.money 1,100⟩⟩] ⟨6,1⟩ = some ⟨0,100,0⟩ ∧
    routed .author (agency 99 .forged) (paid 99)
      [⟨72,3,⟨6,1⟩,⟨71,99,20,.money 1,101⟩⟩] ⟨6,1⟩ = none := by decide

theorem formerRepresentative :
    remaining .author 99 (.revoked false false false) 4 = some 0 ∧
    remaining .requireDisplay 99 (.revoked false false false) 4 = some 100 ∧
    remaining .author 99 (.revoked true false true) 4 = some 100 ∧
    remaining .author 99 (.revoked false true true) 4 = some 100 ∧
    remaining .author 99 (.revoked false false true) 4 = some 0 := by decide

def assigned (n : Nat) : File :=
  ⟨debt,[],[⟨3,7,99,20,⟨3,0⟩,some ⟨4,n⟩⟩],true⟩

theorem formerCreditor :
    routed .author (assigned 2) (paid 99) [] ⟨4,1⟩ = some ⟨100,0,0⟩ ∧
    routed .author (assigned 1) (paid 99) [] ⟨4,1⟩ = some ⟨0,100,0⟩ ∧
    routed .author (assigned 0) (paid 99) [] ⟨4,1⟩ = some ⟨0,100,0⟩ ∧
    routed .author (assigned 2) (paid 98) [] ⟨4,1⟩ = some ⟨0,100,0⟩ := by decide

end Dogma.Recipient
