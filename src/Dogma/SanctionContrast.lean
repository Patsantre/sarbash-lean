import Dogma.PriorityPactTests



set_option autoImplicit false
namespace Dogma.Amount.Pact.Trial

def onThousand (v : Reading) (p : Nat) :=
  credit v (loan 1020) (some clause) none fees ⟨1,2⟩ [event 2 2 p]

theorem sameDebt :
    onThousand .fixedLast 20=some ⟨180,300,500,20⟩ ∧
    onThousand .allByAgreement 20=some ⟨200,300,500,0⟩ ∧
    onThousand .fixedLast 600=some ⟨0,0,400,20⟩ ∧
    onThousand .allByAgreement 600=some ⟨0,0,420,0⟩ ∧
    m0956 .fixedLast (some clause)=some ⟨0,0,80,20⟩ ∧
    m0956 .allByAgreement (some clause)=some ⟨0,0,100,0⟩ := by
  repeat' first | apply And.intro | rfl

theorem lastGroup (s : Sequence) (p : Nat) :
    (remains ⟨s,.last⟩ fees.parts p).late=20-(p-1000) := by
  simp only [remains,rest,finalSlot]
  change 20-min (p-1000) 20=20-(p-1000)
  omega

theorem emptyInformation :
    answers (.actual (paper []))=answers .uncertain ∧
    (answers (.actual (paper []))).length=6 ∧ (answers .silent).length=1 ∧
    (casesAt (loan 1020) fees (event 2 2 1013) .uncertain).map (fun x => x.2.late)=
      [7,7,7,7,7,7] := by
  repeat' first | apply And.intro | rfl
end Dogma.Amount.Pact.Trial
