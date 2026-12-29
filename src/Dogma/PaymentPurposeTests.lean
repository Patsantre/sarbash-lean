import Dogma.PaymentPurpose
set_option autoImplicit false
namespace Dogma.Optional.Purpose.Tests
open Alternative

def forty := {sum with units:=40}
def pair : Pair := ⟨sum,forty,10⟩
def written : Text := ⟨{bake with acts:=[sum,forty]},.hierarchy pair,false⟩
def record (d : Option Act) : Record :=
  ⟨⟨1,17,⟨8,3⟩,⟨17,10,20,d⟩⟩,⟨3,17,⟨12,2⟩,⟨17,10,20,.money 1,40⟩⟩,true,
    ⟨4,17,⟨12,3⟩,⟨17,20,10,forty,some 3⟩⟩⟩
def assess (m : Record) := answers written pair ⟨12,3⟩ m
def sameNote := tape (tender (record (some forty)) forty)
def beginning (i : Act) :=
  decision .literal optional clause ⟨9,1⟩ {Time.blank with primary:=some (Time.start 8 3 i)}

theorem twoUses :
    Time.principalReceipt written.terms pair ⟨12,3⟩ sameNote=true ∧
    Time.settled .literal written.terms pair ⟨12,3⟩ sameNote=true ∧
    decision .literal written pair ⟨12,3⟩ sameNote=some .replacementDone ∧
    assess (record none)=[.rest 60,.replaced] ∧
    assess (record (some forty))=[.replaced] ∧
    assess (record (some sum))=[.rest 60] ∧
    (record (some sum)).paid=(record (some forty)).paid ∧
    (record (some sum)).answer=(record (some forty)).answer ∧
    assess (record (some work))=[] ∧
    assess {record none with answer:={(record none).answer with uid:=1}}=[] ∧
    assess {record none with answer:={(record none).answer with what:={ (record none).answer.what with responseTo:=some 8}}}=[] ∧
    answers written pair ⟨12,2⟩ (record none)=[] ∧
    beginning sum=some .noTitleHere ∧ beginning forty=some .demand := by
  repeat' first | apply And.intro | rfl

end Dogma.Optional.Purpose.Tests
