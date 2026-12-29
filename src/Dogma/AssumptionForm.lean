import Dogma.AssumptionTests
set_option autoImplicit false
set_option maxRecDepth 15000
namespace Dogma.Assumption.Formal
open Obligations.DebtAssumption Obligations.ClaimTransfer.Formality Trials

def ref (key : Key) : Reference Key Person := ⟨17,91,6,7,some [key]⟩
def folder (paper own other severe registered : Nat) (original := Level.written) : Record :=
  let b := late two 3
  let instrument := ref (if own=1 then 21 else 22)
  let file : FileFacts Key Person :=
    {source:=17,originalForm:=some original,originalRegistry:=some 19,agreed:=⟨2,0⟩,completeThrough:=⟨10,0⟩,
     writingRule:=if severe=1 then .expressInvalidity else .proofRestriction,
     instruments:=if paper=1 then [⟨instrument,⟨2,0⟩,⟨2,0⟩,.paper true⟩] else [],
     formSettledOn:=some ⟨5,0⟩,
     otherProof:=if other=1 then .termsEstablishedIndependently else .witnessesAlone,
     provedOn:=some ⟨5,0⟩,
     entries:=if registered=1 then [⟨ref 21,19,.registered,⟨7,0⟩⟩] else []}
  {b with form:=some {ref:=two.ref,facts:=file}}

def verify (r : Record) : Option (List Nat) :=
  match actual two r 9 9,two.registration r 8 ⟨9,0⟩ ⟨9,0⟩ .neitherKnewNorShouldKnow with
  | .ok d,.ok e =>
      match d.finding,e with
      | .form .invalid,.noTransfer => some [1,4]
      | .transferred,.registered => some [0,0]
      | .transferred,.protectedThirdParty => some [0,1]
      | _,_ => none
  | .error (.form .formEvidence),.error (.form .formEvidence) => some [3,5]
  | _,_ => none

def compare (paper own other severe registered : Nat) :=
  verify (folder paper own other severe registered)
theorem referral :
    compare 1 1 0 0 0 = some [0,1] ∧ compare 1 1 0 0 1 = some [0,0] ∧
    compare 1 0 0 0 1 = some [3,5] ∧ compare 1 0 1 0 1 = some [0,0] ∧
    compare 1 0 1 1 1 = some [1,4] ∧
    verify (folder 1 1 1 0 1 .notarial) = some [1,4] ∧
    Cession.Form.fits .minimum (.deal .notarial true) .written = some false := by
  repeat' first | apply And.intro | rfl

end Dogma.Assumption.Formal
