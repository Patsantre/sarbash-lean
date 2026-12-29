import Dogma.PromiseLot
set_option autoImplicit false
namespace Dogma.Personal.Volume.Lot.Tests
open Promise.Window
def assets : Backing.Asset.Fund := ⟨88,0,1,11,7,true,1000⟩
def lien : Backing.Paper := ⟨7,.pledge,true,none,false,true⟩
def assessment : Opinion := ⟨88,1000,11,7,10,.yes,.yes,old,1,⟨3,3⟩⟩
def noBar := {assessment with slight:=.no}
def cash (n : Nat) : Collection := ⟨88,11,7,1,1,⟨3,4⟩,n⟩
def part := {names with guaranty:={names.guaranty with totalPaymentLimit:=some 6}}
def loan10 := {owed old with due:=10}
def run (j : Opinion) (p:=Option.none (α:=Collection)) (f:=assets) (h:=lien) :=
  examine part loan10 ⟨3,3⟩ ⟨3,4⟩ h f j p

theorem supplement :
    run assessment=some [⟨true,true,0,0,6⟩] ∧
    run noBar=some [⟨false,true,10,0,6⟩] ∧
    run {assessment with excessive:=.no}=some [⟨true,false,10,0,6⟩] ∧
    run {assessment with slight:=.unknown}=some [⟨false,true,10,0,6⟩,⟨true,true,0,0,6⟩] ∧
    run {assessment with excessive:=.conflict}=some [] ∧
    run assessment (some (cash 4))=some [] ∧
    run noBar (some (cash 4))=some [⟨false,true,10,4,6⟩] ∧
    run noBar (some (cash 5))=some [⟨false,true,10,5,5⟩] ∧
    run noBar (some (cash 10))=some [⟨false,true,10,10,0⟩] ∧
    run noBar (some (cash 11))=some [] := by
  repeat' first | apply And.intro | rfl

theorem evidence :
    run {assessment with asset:=89}=none ∧
    run {assessment with overdue:=11}=none ∧
    run assessment none {assets with value:=900}=none ∧
    run assessment none {assets with provider:=2}=none ∧
    run assessment none assets {lien with securedId:=8}=none ∧
    run assessment none assets {lien with method:=.retention}=none ∧
    run noBar (some {cash 4 with recipient:=2})=none ∧
    run noBar (some {cash 4 with date:=⟨3,3⟩})=none ∧
    run noBar (some {cash 4 with date:=⟨3,5⟩})=none := by
  repeat' first | apply And.intro | rfl

def second := {old with debt:={old.debt with object:=.money 2}}
def converted := {owed second with currency:=2,due:=10}
def freshAssessment := {noBar with record:=second,unit:=2}

theorem unit :
    examine part converted ⟨3,3⟩ ⟨3,4⟩ lien assets noBar none=none ∧
    examine part converted ⟨3,3⟩ ⟨3,4⟩ lien assets {noBar with unit:=2} none=none ∧
    examine part converted ⟨3,3⟩ ⟨3,4⟩ lien assets freshAssessment none=some [⟨false,true,10,0,6⟩] ∧
    examine part converted ⟨3,3⟩ ⟨3,4⟩ lien assets freshAssessment (some (cash 7))=none ∧
    examine part converted ⟨3,3⟩ ⟨3,4⟩ lien assets freshAssessment
      (some {cash 7 with currency:=2})=some [⟨false,true,10,7,3⟩] ∧
    run {assessment with record:={old with debt:={old.debt with source:=1001}}}=none ∧
    run {assessment with record:={old with debt:={old.debt with creditor:=5}}}=none ∧
    run {assessment with record:={old with defaultAt:=some ⟨3,1⟩}}=none ∧
    run {assessment with asOf:=⟨3,2⟩}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Volume.Lot.Tests
