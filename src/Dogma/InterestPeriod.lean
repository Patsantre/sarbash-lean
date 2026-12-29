import Dogma.InterestTitle



set_option autoImplicit false
namespace Dogma.Interest

inductive Beginning where | receipt | breach | specified (day : Nat)
  deriving Repr, DecidableEq

structure Window where
  delivered : Nat
  lateFrom : Nat
  untilDay : Nat
  deriving Repr, DecidableEq

def first (c : Relation) (w : Window) (v : Beginning) :=
  match v with
  | .specified d => d
  | .receipt => w.delivered
  | .breach => if c.purpose == Setting.loan then w.delivered else w.lateFrom

def running (c : Relation) (w : Window) (v : Beginning) (day : Nat) :=
  decide (first c w v ≤ day) && decide (day < w.untilDay)

def Active (c : Relation) (w : Window) (v : Beginning) (d : Nat) :=
  d < w.untilDay ∧
    ((v = .receipt ∧ w.delivered ≤ d) ∨
      (v = .breach ∧
       ((c.purpose = .loan ∧ w.delivered ≤ d) ∨ (c.purpose ≠ .loan ∧ w.lateFrom ≤ d))) ∨
      (∃ a, v = .specified a ∧ a ≤ d))

theorem running_iff (c : Relation) (w : Window) (v : Beginning) (d : Nat) :
    running c w v d = true ↔ Active c w v d := by
  cases v <;> by_cases u : c.purpose = .loan <;> simp [running,first,Active,u,and_comm]



def situation (c : Relation) (w : Window) (v : Beginning) (s : Scope)
    (otherGround : Bool) (day : Nat) :=
  (liable (title s c) && running c w v day,
   otherGround && decide (w.lateFrom ≤ day) && decide (day < w.untilDay))

theorem concurrent (c : Relation) (w : Window) (v : Beginning) (s : Scope)
    (g : Bool) (d : Nat) :
    situation c w v s g d = (true,true) ↔
      Positive s c ∧ Active c w v d ∧ g = true ∧ w.lateFrom ≤ d := by
  simp only [situation,Prod.mk.injEq,Bool.and_eq_true,title_iff,running_iff,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.1.1,h.2.1.2⟩,
    fun h => ⟨⟨h.1,h.2.1⟩,⟨h.2.2.1,h.2.2.2⟩,h.2.1.1⟩⟩

abbrev Schedule := Nat → Option Nat
inductive Rate where | agreed (value : Nat) | refinancing | unclear
  deriving Repr, DecidableEq

def rate (curve : Schedule) (term : Rate) (d : Nat) : Option Nat :=
  match term with
  | .agreed v => some v
  | .refinancing => curve d
  | .unclear => none

theorem rate_iff (t : Schedule) (term : Rate) (d r : Nat) :
    rate t term d = some r ↔ term = .agreed r ∨ (term = .refinancing ∧ t d = some r) := by
  cases term <;> simp [rate]



def dayCharge (principal pricing : Schedule) (d : Nat) : Option Nat := do
  let p ← principal d
  if p == 0 then some 0 else (pricing d).map (fun r => p*r)

def One (p r : Schedule) (d x : Nat) :=
  (p d = some 0 ∧ x = 0) ∨
  (∃ n k, p d = some n ∧ 0 < n ∧ r d = some k ∧ x = n*k)

theorem day_iff (p r : Schedule) (d x : Nat) : dayCharge p r d = some x ↔ One p r d x := by
  unfold dayCharge One
  cases p d with
  | none => simp
  | some n =>
    by_cases z : n = 0
    · simp [z]; exact eq_comm
    · cases r d <;> simp [z,Nat.pos_iff_ne_zero]
      exact eq_comm

def accrue (p r : Schedule) : Nat → Nat → Option Nat
  | _,0 => some 0
  | d,n+1 => do
    let x ← dayCharge p r d
    let y ← accrue p r (d+1) n
    some (x+y)

inductive InterestDue (p r : Schedule) : Nat → Nat → Nat → Prop
  | empty (d : Nat) : InterestDue p r d 0 0
  | next {d n x y : Nat} (today : One p r d x)
      (rest : InterestDue p r (d+1) n y) : InterestDue p r d (n+1) (x+y)

theorem accrue_iff (p r : Schedule) (d n z : Nat) :
    accrue p r d n = some z ↔ InterestDue p r d n z := by
  constructor
  · induction n generalizing d z with
    | zero => intro h; cases h; exact .empty _
    | succ n ih =>
      simp only [accrue,bind,Option.bind_eq_some,Option.some.injEq,day_iff]
      rintro ⟨x,h,y,u,rfl⟩
      exact .next h (ih _ _ u)
  · intro h
    induction h with
    | empty => rfl
    | next t _ ih => rw [accrue,(day_iff _ _ _ _).mpr t,ih]; rfl

theorem no_charge_iff (p r : Schedule) (d n : Nat) :
    accrue p r d n = none ↔ ¬∃ x, InterestDue p r d n x := by
  simp only [← accrue_iff]
  cases accrue p r d n <;> simp

theorem periods (p r : Schedule) (d m n x y : Nat)
    (left : accrue p r d m = some x) (right : accrue p r (d+m) n = some y) :
    accrue p r d (m+n) = some (x+y) := by
  induction m generalizing d x with
  | zero =>
    have a : 0 = x := Option.some.inj left
    subst x; simpa using right
  | succ m ih =>
    simp only [accrue,bind,Option.bind_eq_some,Option.some.injEq] at left
    obtain ⟨u,a,v,h,rfl⟩ := left
    rw [Nat.succ_add,accrue,a,ih (d+1) v h (by rw [show d+1+m = d+(m+1) by omega]; exact right)]
    simp [Nat.add_assoc]

def roundHalfUp (amount scale : Nat) :=
  if 0 < scale then some ((amount + scale/2)/scale) else none

theorem rounding_iff (m n k : Nat) :
    roundHalfUp m n = some k ↔
    0 < n ∧ k*n ≤ m+n/2 ∧ m+n/2 < (k+1)*n := by
  unfold roundHalfUp
  split
  · next h =>
    rw [← Nat.le_div_iff_mul_le h,← Nat.div_lt_iff_lt_mul h,Option.some.injEq]
    omega
  · simp_all

end Dogma.Interest
