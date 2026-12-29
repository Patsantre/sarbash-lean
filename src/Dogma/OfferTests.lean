import Dogma.OfferOutcome
set_option autoImplicit false
namespace Dogma.Foreign.PersonalOffer.Tests
open Actor
def reply (t : Tender) (a : Choice) : Item Response :=
  let x := t.frame.proposal
  ⟨12,t.frame.principal.deal,⟨5,2⟩,⟨t.frame.principal.creditor,x.what.giver,t.frame.principal,x.uid,a⟩⟩
def atFive (t : Tender) (xs : List (Item Response)) (i:=2) :=
  judge .listed t ⟨5,i⟩ xs
def no := reply (service true) .decline
def yes := reply (service true) .accept
def owing := some (service true).frame.principal.answer

theorem choices :
    options .listed (service true)=[.accept,.decline] ∧
    exposed .listed (service true)=[10,30] ∧
    atFive (service true) [no] 1=some ⟨none,none,owing⟩ ∧
    atFive (service true) [no]=some ⟨some .decline,some true,owing⟩ ∧
    atFive (service true) [yes]=some ⟨some .accept,some true,none⟩ ∧
    atFive (service false) [no]=some ⟨some .decline,some false,owing⟩ ∧
    atFive (service false) [yes]=some ⟨some .accept,some true,none⟩ ∧
    exposed .listed (service false)=[] ∧
    atFive (service true) [no,{yes with time:=⟨5,3⟩,uid:=13}] 3=none ∧
    atFive (service true) [{no with uid:=8}]=none ∧
    atFive (service true) [{no with uid:=6}]=none ∧
    atFive (service true) [{no with what:={no.what with byWhom:=31}}]=atFive (service true) [] ∧
    atFive (service true) [{no with what:={no.what with toWhom:=10}}]=atFive (service true) [] ∧
    atFive (service true) [{no with what:={no.what with debt:={no.what.debt with source:=19}}}]=
      atFive (service true) [] := by
  repeat' first | apply And.intro | rfl

def own : Tender := {frame:=forDebtor (.money 1) 30 5 100,due:=⟨5,0⟩}
theorem ground :
    options .listed own=[.accept] ∧
    atFive own [reply own .decline]=some ⟨some .decline,some false,some own.frame.principal.answer⟩ ∧
    own.frame.principal.answer.against=10 ∧
    options .listed {own with due:=⟨5,1⟩}=[] ∧
    atFive {own with due:=⟨5,1⟩} [reply own .decline]=none ∧
    options .listed {own with selectPerson:=[.law]}=[.accept,.decline] ∧
    options .listed {own with selectPerson:=[.regulation]}=[.accept,.decline] ∧
    options .listed {own with selectPerson:=[.contract]}=[.accept,.decline] ∧
    options .listed {own with selectPerson:=[.essence]}=[.accept,.decline] := by
  repeat' first | apply And.intro | rfl
end Dogma.Foreign.PersonalOffer.Tests
