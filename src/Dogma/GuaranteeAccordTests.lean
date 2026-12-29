import Dogma.GuaranteeAccordFile
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
namespace Dogma.Guarantee.End.Accord.Trials
open Obligations.IndependentGuarantee.Release

def s : Intake.Dispatch := ⟨bank,Call.prescribed,Sent.send .dispatched 1,.prohibited,none⟩
def draft (need : Bool) : Case := ⟨s,need,[],100,[Call.amended],[],none,[],⟨15,1⟩⟩
def initial (need : Bool) :=
  let y := draft need
  {y with marks:=[⟨page y,3,.law,true⟩]}
def pact : Deal := ⟨⟨End.offer,⟨13,1⟩,End.reply⟩,⟨14,2⟩⟩
def other : Deal := ⟨⟨{End.offer with sender:=1,toParty:=3},⟨13,1⟩,
  {End.reply with sender:=3,toParty:=1}⟩,⟨14,2⟩⟩
def actual : Delivery :=
  ⟨{guarantee:=5,recipient:=3,forHolder:=1,item:=.issuedInstrument},⟨15,1⟩⟩
def signed := {initial true with assent:=some pact}
def free := {initial false with assent:=some pact}

theorem letters :
    assess .term (initial false)=some false ∧
    assess .term {free with cut:=⟨14,1⟩}=some false ∧
    assess .term {free with cut:=⟨14,2⟩}=some true ∧
    assess .term {free with assent:=some other}=some true ∧
    assess .term {free with assent:=some {pact with wording:=
      {pact.wording with acceptance:={End.reply with sender:=2}}}}=some false ∧
    assess .term {free with assent:=some {pact with wording:=
      {pact.wording with offer:={End.offer with operative:=false}}}}=some false ∧
    assess .term {free with assent:=some {pact with wording:=
      {pact.wording with acceptance:={End.reply with text:=7}}}}=some false ∧
    assess .term {free with assent:=some {pact with received:=⟨13,2⟩}}=some false := by
  repeat' first | apply And.intro | rfl

theorem paper :
    assess .term signed=some false ∧
    assess .always free=some false ∧
    assess .term {signed with needs:=false}=none ∧
    assess .term {initial true with items:=[actual]}=some false ∧
    assess .term {signed with items:=[actual],cut:=⟨15,0⟩}=some false ∧
    assess .term {signed with items:=[actual]}=some true ∧
    assess .always {signed with items:=[actual]}=some true ∧
    assess .term {signed with items:=[{actual with item:={actual.item with item:=.copyOnly}}]}=some false ∧
    assess .term {signed with items:=[{actual with item:={actual.item with recipient:=2}}]}=some false := by
  repeat' first | apply And.intro | rfl

def full := Ledger.money 1 12 1 8 100
def paidOut (h : Ledger.History) := assess .term {initial true with history:=h}
theorem routes :
    paidOut [Ledger.money 1 12 1 8 99]=some false ∧ paidOut [full]=some true ∧
    paidOut [Ledger.money 1 12 1 8 99,Ledger.money 2 12 2 8 1]=some true ∧
    paidOut [{full with what:={full.what with beneficiary:=2}}]=some false ∧
    paidOut [{full with what:={full.what with received:=false}}]=some false ∧
    paidOut [{full with what:={full.what with call:=9}}]=none ∧
    paidOut [full,full]=none ∧
    assess .always {initial true with history:=[full]}=some true ∧
    assess .term {initial true with cut:=⟨20,100⟩}=some false ∧
    assess .term {initial true with cut:=⟨21,0⟩}=some true ∧
    assess .always {initial true with cut:=⟨21,0⟩}=some true := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.End.Accord.Trials
