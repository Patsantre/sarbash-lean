import Dogma.AgencyResponse
import Dogma.OfferTests
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Dogma.Agency.Other.Replies
open Actor Foreign Foreign.PersonalOffer Foreign.PersonalOffer.Tests

def alone := {service true with frame:=forDebtor (.service 40) 30 5 100}
def half := {service true with
  frame:={forDebtor (.service 40) 30 5 50 with directions:=[instruction true false]}
  partRules:=[⟨.terms,7,some 5,some 50⟩]}
def another := {half with frame:={half.frame with
  proposal:={half.frame.proposal with what:={half.frame.proposal.what with recipient:=68}}}}
def old := some ({half.frame.principal with units:=50} : Bond).answer
def meeting (c : Recipient.Capacity) (xs : List (Item Response)) :=
  hearing ⟨half.frame.principal,[⟨68,20,7,17,c⟩],[],false⟩ .listed another ⟨5,2⟩ xs

theorem choicesNow :
    grounds .listed alone=[] ∧ options .listed alone=[.accept,.decline] ∧
    exposed .listed alone=[30] ∧
    atFive alone [yes]=some ⟨some .accept,some true,none⟩ ∧
    atFive alone [no]=some ⟨some .decline,some true,owing⟩ ∧
    atFive alone []=some ⟨none,none,owing⟩ ∧
    options .listed half=[.accept,.decline] ∧ exposed .listed half=[10,30] ∧
    atFive half [yes]=some ⟨some .accept,some true,old⟩ ∧
    atFive half [no]=some ⟨some .decline,some true,owing⟩ ∧
    meeting .valid [yes]=atFive half [yes] ∧ meeting .valid [no]=atFive half [no] ∧
    meeting .forged [yes]=none ∧
    meeting .valid [{yes with what:={yes.what with byWhom:=68}}]=atFive half [] ∧
    atFive {half with allTogether:=true} [yes]=none ∧
    atFive {half with elsewhereDefective:=true} [yes]=none ∧
    atFive {half with partRules:=[⟨.terms,7,some 5,some 51⟩]} [yes]=atFive half [yes] := by decide

def free := {half with partRules:=[]}
def optional (xs : List (Item Response)) (c : Recipient.Capacity := .valid) :=
  hearing ⟨half.frame.principal,[⟨68,20,7,17,c⟩],[],false⟩ .listed
    {another with partRules:=[]} ⟨5,2⟩ xs

theorem divisibleByChoice :
    options .listed free=[.accept,.decline] ∧ exposed .listed free=[10,30] ∧
    must .listed free=false ∧
    atFive free [yes]=some ⟨some .accept,some true,old⟩ ∧
    atFive free [no]=some ⟨some .decline,some true,owing⟩ ∧
    optional [yes]=atFive free [yes] ∧ optional [no]=atFive free [no] ∧
    optional []=some ⟨none,none,owing⟩ ∧
    optional [yes] .forged=none ∧
    exposed .listed {free with frame:={free.frame with directions:=[]}}=[30] ∧
    atFive {free with divisible:=false} [yes]=none ∧
    atFive {free with allTogether:=true} [yes]=none ∧
    atFive {free with elsewhereDefective:=true} [yes]=none := by decide

end Dogma.Agency.Other.Replies
