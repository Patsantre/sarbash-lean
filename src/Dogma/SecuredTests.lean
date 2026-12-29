import Dogma.SecuredInventory
import Dogma.CompetitionFileTests
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
namespace Dogma.Competition.Attach.Tests
open Replacement Book Cession.Bundle

def statutory := {cover with term:={key:=77,law:=some .retain}}
def byStatute : Limits := {lawKeepsSecurity:=true}
def byAgreement : Limits := {agreementKeepsSecurity:=true}
def withOne (s : Satellite) := {list with entries:=[interest,s]}
def omit (x : Attributes) := audit .quotation payment {} x list
theorem reasons :
    inspect (withOne statutory) byStatute=some (20,60,30,10,40,⟨8,9⟩,some 55,none) ∧
    inspect (withOne onlyHere) byAgreement=inspect (withOne statutory) byStatute ∧
    inspect (withOne onlyHere) byStatute=none ∧
    inspect (withOne statutory) byAgreement=none ∧
    inspect (withOne {onlyHere with term:={onlyHere.term with valid:=false}}) byAgreement=none ∧
    inspect (withOne {onlyHere with term:={onlyHere.term with law:=some .convey}})=inspect list ∧
    omit {details with interestTerms:=none,security:=none}=none ∧
    omit {details with interestTerms:=none}=none ∧ omit {details with security:=none}=none ∧
    inspect {list with entries:=[interest,cover,{cover with term:={key:=78}}]}=none ∧
    inspect {list with entries:=[interest,cover,{cover with term:={key:=78},since:=⟨9,2⟩}]}=
      inspect list ∧
    usingSecurity .originalFirst payment .quotation byStatute details onlyHere 0=[] := by
  repeat' first | apply And.intro | rfl

def bigger := {cover with amount:=some 71}
def levy (i : Inventory) (s : Satellite) :=
  presented .originalFirst payment .quotation {} details i s 0
theorem oneLimit :
    levy list bigger=[] ∧ levy (withOne bigger) cover=[] ∧
    ⟨⟨60,10⟩,⟨0,0⟩,⟨0,30⟩⟩ ∈ levy list cover ∧
    ⟨⟨60,11⟩,⟨0,0⟩,⟨0,29⟩⟩ ∈ levy (withOne bigger) bigger := by
  decide
end Dogma.Competition.Attach.Tests
