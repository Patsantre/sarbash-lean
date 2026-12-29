import Dogma.AgencyPart
import Dogma.PartRiskTests
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Agency.Parts
open Recipient Instalments
open Instalments.Risk.Tests (free)

def file (u : Person) (c : Capacity) : File := ⟨price.debt,[⟨u,20,7,3,c⟩],[],false⟩
def transfer (u : Person) := {offer 37 12 with what:={(offer 37 12).what with recipient:=u}}
def clause := {free with provisions:=[⟨.terms,7,some 12,some 37⟩],sources:=.paragraph}
def no (u : Person) : Item Risk.Denial := ⟨8,3,⟨12,2⟩,⟨4,u,10⟩⟩
def review (u : Person) (c : Capacity) (p : Policy) (paid : Bool)
    (xs : List (Item Risk.Denial)) :=
  part (file u c) p ⟨transfer u,7,paid⟩ ⟨12,3⟩ xs

theorem equalTerms :
    review 20 .none clause false []=some ⟨true,false,false,false,100⟩ ∧
    review 68 .valid clause false []=review 20 .none clause false [] ∧
    review 82 (.period ⟨12,1⟩ ⟨12,2⟩) clause true []=some ⟨true,false,false,false,63⟩ ∧
    review 68 .valid clause false [no 20]=some ⟨true,false,true,false,100⟩ ∧
    review 68 .valid free false [no 20]=some ⟨false,true,true,true,100⟩ ∧
    review 68 .valid free false [no 68]=some ⟨false,true,false,false,100⟩ ∧
    review 68 .valid free true []=some ⟨false,true,false,false,63⟩ := by decide

theorem bound :
    review 68 .forged free true []=none ∧
    review 10 .valid clause true []=none ∧
    review 68 (.period ⟨11,1⟩ ⟨12,1⟩) clause true []=none ∧
    part (file 82 .valid) clause ⟨transfer 68,7,true⟩ ⟨12,1⟩ []=none ∧
    part {file 68 .valid with mandates:=[⟨68,21,7,3,.valid⟩]} clause
      ⟨transfer 68,7,true⟩ ⟨12,1⟩ []=none ∧
    part (file 68 .valid) clause ⟨{transfer 68 with deal:=9},7,true⟩ ⟨12,1⟩ []=none ∧
    part (file 68 .valid) clause ⟨transfer 68,7,true⟩ ⟨12,0⟩ []=none := by decide

def lost := file 68 (.revoked false false false)
theorem endOfAuthority :
    address lost (transfer 68)=false ∧
    recognized .author lost (transfer 68)=true ∧
    recognized .requireDisplay lost (transfer 68)=false ∧
    routed .author lost (transfer 68) [] ⟨12,1⟩=some (settle 100 37) ∧
    review 68 (.revoked false false false) clause false []=none := by decide
end Dogma.Agency.Parts
