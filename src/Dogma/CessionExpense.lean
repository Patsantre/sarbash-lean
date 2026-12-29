import Dogma.CessionCostSource
set_option autoImplicit false
namespace Dogma.Cession.Cost
inductive Method where | item | net
  deriving DecidableEq, Repr

def principal (mode : Method) (z : Totals) :=
  match mode with | .item => z.positive | .net => z.actual-z.ordinary

structure Balance where
  base : Nat
  offset : Nat
  openSum : Nat
  excess : Nat
  move : Move
  unit : Key
  deriving DecidableEq, Repr

def pay (m : Move) (u : Key) (base old buyer : Nat) : Balance :=
  ⟨base,min (old+buyer) base,base-(old+buyer),old+buyer-base,m,u⟩

def Calculated (n a b : Nat) (z : Balance) :=
  z.base = n ∧ z.offset+z.openSum = n ∧ z.offset+z.excess = a+b ∧
    (z.openSum = 0 ∨ z.excess = 0)

theorem pay_iff (m u) (n a b : Nat) (z : Balance) :
    pay m u n a b = z ↔ z.move=m ∧ z.unit=u ∧ Calculated n a b z := by
  cases z
  simp [Calculated,pay]
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩; simp; omega
  · rintro ⟨rfl,rfl,rfl,h⟩; simp; omega

def actual (f : Facts) (mode : Method) (z : Totals) := pay f.event.move f.unit (principal mode z) z.old z.buyer

theorem negative (v : Reading) (f : Facts) (t : Moment) (xs : List (Item Entry)) :
    let z := totals v f t xs
    (actual f .net z).openSum ≤ (actual f .item z).openSum ∧
    (actual f .net z).excess ≥ (actual f .item z).excess := by
  have h := bound v f t xs
  dsimp [actual,pay,principal] at *
  omega



def demand (z : Balance) (claimant p : Person) (unit n : Nat) :=
  claimant==z.move.debtor && (p==z.move.old || p==z.move.next) &&
    unit==z.unit && decide (0<n ∧ n≤z.openSum)

theorem demand_iff (z : Balance) (claimant p : Person) (unit n : Nat) :
    demand z claimant p unit n=true ↔ claimant=z.move.debtor ∧
      (p=z.move.old ∨ p=z.move.next) ∧ unit=z.unit ∧ 0<n ∧ n≤z.openSum := by
  simp [demand,and_assoc]

theorem once (n a b x y : Nat) (m : Move) (p q : Person) (unit : Key)
    (u : demand (pay m unit n a b) m.debtor p unit x = true)
    (v : demand (pay m unit n (a+x) b) m.debtor q unit y = true) :
    a+b+x+y ≤ n ∧ (pay m unit n (a+x) (b+y)).openSum = n-(a+b+x+y) := by
  simp only [demand_iff,pay] at *
  omega

def review (v : Reading) (method : Method) (f : Facts) (t : Moment) (xs : List (Item Entry)) :=
  if source v f t = .usual ∧ Trace.ordered (xs.filter (fun x => x.time.through t)) = true
  then some (actual f method (totals v f t xs)) else none

theorem review_iff (v : Reading) (method : Method) (f : Facts) (t : Moment)
    (xs : List (Item Entry)) (z : Balance) :
    review v method f t xs = some z ↔
    Covers v f t ∧ f.special=false ∧ Trace.Admissible (xs.filter (fun x => x.time.through t)) ∧
      z.move=f.event.move ∧ z.unit=f.unit ∧
      let a := totals v f t xs
      Calculated (principal method a) a.old a.buyer z := by
  have a := (source_iff v f t).1
  have k := Trace.ordered_iff (xs.filter (fun x => x.time.through t))
  unfold review
  split
  · next h => simp [(a.mp h.1).1,(a.mp h.1).2,k.mp h.2,actual,pay_iff]
  · next h =>
    simp;intro d e z;exact False.elim (h ⟨a.mpr ⟨d,e⟩,k.mpr z⟩)

def actualAndGoal (v : Reading) (method : Method) (f : Facts) (t : Moment)
    (xs : List (Item Entry)) (g : Forecast) :=
  (review v method f t xs).map fun z =>
    let a := totals v f t xs
    let n := if before v f t g then max z.base g.estimate else z.base
    (z,pay f.event.move f.unit n a.old a.buyer)

theorem singlePurpose (v : Reading) (method : Method) (f : Facts) (t : Moment)
    (xs : List (Item Entry)) (g : Forecast) (z w : Balance)
    (h : actualAndGoal v method f t xs g = some (z,w)) :
    w.openSum = z.openSum + (if before v f t g then g.estimate-z.base-z.excess else 0) := by
  unfold actualAndGoal review at h
  by_cases q : source v f t = .usual ∧ Trace.ordered (xs.filter (fun x => x.time.through t)) = true
  · rw [if_pos q] at h
    cases h
    cases k : before v f t g <;> simp [actual,pay,k] <;> omega
  · rw [if_neg q] at h;cases h
end Dogma.Cession.Cost
