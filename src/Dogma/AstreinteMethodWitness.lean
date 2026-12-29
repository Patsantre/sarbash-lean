import Dogma.AstreinteMethodTests
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Redress.Nature.Choice.Act.Method.Tests



theorem asKnown :
    caseAt prior reverse [{blocked with certified:=⟨12,4⟩}] =
      some ⟨piece 0 5 0 2 none 33 7 26,true,.unknown⟩ ∧
    caseAt prior reverse [{blocked with certified:=⟨12,3⟩}] =
      some ⟨piece 0 5 0 2 none 33 7 26,true,.yes⟩ ∧
    caseAt last reverse [{blocked with certified:=⟨12,4⟩}] =
      some ⟨paid,false,.yes⟩ ∧
    caseAt last reverse [{blocked with certified:=⟨12,4⟩,occurred:=⟨12,4⟩}] =
      some ⟨paid,false,.unknown⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Nature.Choice.Act.Method.Tests
