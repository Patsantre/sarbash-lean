import Dogma.PledgeDocTrials


set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Endorsement.Date
instance (b z d) : Decidable (Sent b z d) := by unfold Sent; infer_instance

def visible (b z d) := if Sent b z d then some d else none

def atCut (b : Case) (g : Scope) (v : Test) (n : Nat) (d : Papers.Act) :=
  match titleOf b with
  | none => []
  | some z => review b g v n (visible b z d)

theorem cut_iff (b g v n d r u) : (r,u) ∈ atCut b g v n d ↔
    ∃ z, titleOf b=some z ∧ clause b .security=some true ∧ other b g=true ∧
      Covered z g r.interest ∧ Feasible v z n r ∧ check b z r (visible b z d)=u := by
  cases h : titleOf b with
  | none => simp [atCut,h]
  | some z => simp [atCut,h,review_iff]

theorem flag (b z r d) : check b z r (visible b z d)=.discrepancy ↔
    Sent b z d ∧ r.interest.fresh<d.quantity := by
  by_cases h : Sent b z d
  · simp [visible,h,excess,h.2.2.1,h.2.2.2.1]
  simp [visible,h,check]

theorem credit (b z r d k l) (pos : 0<k) :
    check b z r (visible b z d)=.amount k l ↔
      Sent b z d ∧ d.quantity=k ∧ k+l=r.interest.fresh := by
  by_cases h : Sent b z d
  · simp [visible,h,accepted _ _ _ _ _ _ pos]
  simp [visible,h,check,Nat.ne_of_lt pos]

theorem later (b g v n d) (h : d.when.through b.cut=false) :
    atCut b g v n d = review b g v n none := by
  cases k : titleOf b with
  | none => simp [atCut,k,review]
  | some z =>
    have nope : ¬ Sent b z d := fun p => by simp [Sent,h] at p
    simp [atCut,k,visible,nope]

theorem sameTitle (b g v n d) : (atCut b g v n d).map Prod.fst=quotes b g v n := by
  cases h : titleOf b with
  | none => simp [atCut,quotes,h]
  | some z => simp [atCut,h,unchanged]

open Collateral.Trial Endorsement.Trial
def view (d : Papers.Act) :=
  (atCut (file 2) (collateral 1 none) .allClaims 2 d).map fun y => (y.1.interest.fresh,y.2)
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
theorem examples :
    sheet 2 (some {act 2 with when:=⟨3,2⟩})=[(1,.discrepancy)] ∧
    view {act 2 with when:=⟨3,2⟩}=[(1,.amount 0 1)] ∧
    view {act 1 with when:=⟨3,2⟩}=[(1,.amount 0 1)] ∧
    view {act 2 with toParty:=1}=[(1,.amount 0 1)] ∧
    view {act 2 with byParty:=0}=[(1,.amount 0 1)] ∧
    view {act 2 with when:=⟨3,1⟩}=[(1,.discrepancy)] ∧
    view {act 1 with when:=⟨3,1⟩}=[(1,.amount 1 0)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.Collateral.Endorsement.Date
