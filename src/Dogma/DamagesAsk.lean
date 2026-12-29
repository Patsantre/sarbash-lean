import Dogma.DamagesJoint



set_option autoImplicit false
namespace Dogma.Injury.Selection
open Obligations.Damages.PenaltyRecovery (Remedy)
open Obligations.Penalty (DamagesRule)
open Forfeit.Court.Total (Pair)
open Redress

inductive Coverage where | accrued | received deriving Repr, DecidableEq

def permits (r : DamagesRule) (k : Remedy) :=
  match r with
  | .chooseLoss => k == Remedy.damages
  | .exclusive | .choosePenalty => k == Remedy.penalty
  | .offset | .cumulative => true

def sought (reading : Coverage) (k : Remedy) (r : DamagesRule)
    (d paidFee paidLoss : Nat) (openCosts : Nat × Nat) :=
  match k with
  | .penalty => openCosts.1
  | .damages =>
    if reading == Coverage.received && r == DamagesRule.offset then
      min (d-(paidFee+paidLoss)) (openCosts.1+openCosts.2)
    else openCosts.2

theorem cannotEnlarge (reading k r d p q z) : sought reading k r d p q z ≤ z.1+z.2 := by
  cases k <;> simp [sought]
  · omega
  · split <;> omega

theorem afterPenalty (reading p d paid) (enough : p ≤ paid) :
    sought reading .damages .offset d paid 0 (remaining .after .offset p d none paid 0) =
    d-paid := by
  have h := total .after p d none paid 0
  simp [base,before,ceiling,Option.elim] at h
  cases reading <;> simp [sought] <;> omega

def filed (t : Event) (s : Moment) (x : Item Action) :=
  qualifies .request t x.time x && x.what.phase == Phase.filed && evidence s x == Evidence.yes

def legalChoice (reading : Coverage) (v : Lock) (t : Event) (s : Moment)
    (history : List (Item Action)) (x : Item Action) (src : Option Source)
    (e : Cap.Entry) (a : Pair) (ps : List (Item Delivery)) :=
  if filed t s x then
    let funds := read t a x.time ps
    let answers := settle v .after t x.time s (history++[x]) src e none a ps
    (answers.filter (fun row => permits row.1 x.what.remedy)).map (fun row =>
      (row.1,sought reading x.what.remedy row.1 a.loss.units funds.1 funds.2 row.2))
  else []

theorem legalChoice_iff (reading v t s history x src e a ps r n) :
    (r,n) ∈ legalChoice reading v t s history x src e a ps ↔
      filed t s x = true ∧ permits r x.what.remedy = true ∧
      ∃ z, (r,z) ∈ settle v .after t x.time s (history++[x]) src e none a ps ∧
        sought reading x.what.remedy r a.loss.units (read t a x.time ps).1 (read t a x.time ps).2 z=n := by
  unfold legalChoice
  cases filed t s x <;> simp [List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨w,z⟩,⟨m,q⟩,j,k⟩
    simp only at j
    subst w
    exact ⟨q,z,m,k⟩
  · rintro ⟨q,z,m,k⟩
    exact ⟨(r,z),⟨m,q⟩,rfl,k⟩



def incompatibleCash (r : DamagesRule) (funds : Nat × Nat) :=
  match r with
  | .chooseLoss => funds.1
  | .exclusive | .choosePenalty => funds.2
  | .offset | .cumulative => 0

def petition (reading : Coverage) (v : Lock) (t : Event) (s : Moment)
    (history : List (Item Action)) (x : Item Action) (src : Option Source)
    (e : Cap.Entry) (a : Pair) (ps : List (Item Delivery)) :=
  (legalChoice reading v t s history x src e a ps).filter fun y =>
    incompatibleCash y.1 (read t a x.time ps) == 0

theorem petition_iff (reading v t s history x src e a ps r n) :
    (r,n) ∈ petition reading v t s history x src e a ps ↔
      (r,n) ∈ legalChoice reading v t s history x src e a ps ∧
      incompatibleCash r (read t a x.time ps) = 0 := by
  simp [petition,List.mem_filter]

theorem noMix (reading v t s history x src e a ps r n)
    (h : (r,n) ∈ petition reading v t s history x src e a ps) :
    (r=.chooseLoss → (read t a x.time ps).1=0) ∧
    (r=.choosePenalty → (read t a x.time ps).2=0) := by
  have paid := ((petition_iff ..).mp h).2
  cases r <;> simp_all [incompatibleCash]

theorem noSecondRemedy (reading v t s history x src e a ps r n)
    (h : (r,n) ∈ petition reading v t s history x src e a ps)
    (k : x.what.remedy = .damages) : r ≠ .choosePenalty ∧ r ≠ .exclusive := by
  have p := ((legalChoice_iff ..).mp ((petition_iff ..).mp h).1).2.1
  cases r <;> simp [permits,k] at p ⊢

end Dogma.Injury.Selection
