import Dogma.EndorsementDate


set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Endorsement.Tie
open Endorsement.Trial Collateral.Trial
def concurrent (b : Case) (z : Result) (a : Papers.Act) :=
  a.byParty=b.payment.i.creditor ∧ a.toParty=b.payment.i.surety ∧
  a.category=.endorsement ∧ z.terms.security=some a.key ∧
  z.date.through a.when=true ∧ a.when.through b.cut=true
instance (b z a) : Decidable (concurrent b z a) := by unfold concurrent; infer_instance

theorem difference (b z a) :
    Sent b z a ↔ concurrent b z a ∧ z.date≠a.when := by
  simp only [Sent,concurrent,Moment.through,Bool.or_eq_true,beq_iff_eq]
  have ne : z.date.earlier a.when=true → z.date≠a.when := by
    intro h eq
    rw [eq,Moment.before_iff] at h
    omega
  constructor
  · rintro ⟨x,y,k,r,t,g⟩; exact ⟨⟨x,y,k,r,Or.inr t,g⟩,ne t⟩
  rintro ⟨⟨x,y,k,r,t,g⟩,n⟩; exact ⟨x,y,k,r,t.resolve_left n,g⟩

def compare (b : Case) (z : Result) (r : Sale) (d : Papers.Act) :=
  if concurrent b z d ∧ d.quantity≤r.interest.fresh then
    Answer.amount d.quantity (r.interest.fresh-d.quantity)
  else check b z r (Date.visible b z d)

def inclusive (t : Moment) : List (Nat × Answer) :=
  let b := file 2
  let d := {act 1 with when:=t}
  match titleOf b with
  | none => []
  | some z => (quotes b (collateral 1 none) .allClaims 2).map fun (r : Sale) =>
      (r.interest.fresh,compare b z r d)
set_option maxRecDepth 20000
set_option maxHeartbeats 4500000
theorem now :
    inclusive ⟨2,0⟩=[(1,.amount 0 1)] ∧
    inclusive ⟨2,1⟩=[(1,.amount 1 0)] ∧
    Date.view {act 1 with when:=⟨2,1⟩}=[(1,.amount 0 1)] ∧
    inclusive ⟨2,2⟩=[(1,.amount 1 0)] ∧
    Date.view {act 1 with when:=⟨2,2⟩}=[(1,.amount 1 0)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.Collateral.Endorsement.Tie
