import Dogma.CededRecordsTests

set_option autoImplicit false
namespace Dogma.Cession.CededRecords.Tests

def lateProof := {sent with log:=[{copy with known:=⟨8,1⟩},sheet,dataRow]}

theorem sameRight :
    amounts lateProof = amounts sent ∧
    checkList lateProof = some ([.unverified,.delivered,.delivered],.unknown) ∧
    checkList {lateProof with seen:=⟨8,1⟩} = some ([.delivered,.delivered,.delivered],.yes) := by
  exact ⟨rfl,rfl,rfl⟩

end Dogma.Cession.CededRecords.Tests
