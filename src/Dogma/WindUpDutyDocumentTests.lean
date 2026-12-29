import Dogma.WindUpDutyTests
import Dogma.WindUpDutyDocument
set_option autoImplicit false
namespace Dogma.Windup.Duty.Cases
open Windup.Tests (cut)
open Mortal.Tests (day)
def otherOrigin := {claim with deal:=claim.deal+1}
def otherSheet := {initial 9 with debts:=[otherOrigin]}
theorem turned :
    review otherSheet (day 3) cut otherOrigin early = some ⟨⟨0,10,some otherOrigin⟩,10,.inProcess⟩ ∧
    inspect otherSheet (day 3) cut otherOrigin = some ⟨0,10,some otherOrigin⟩ ∧
    review otherSheet (day 3) cut claim early = none ∧
    review {otherSheet with acts:=[Windup.Tests.paid 9]} (day 5) cut otherOrigin early=none := by
  repeat' first | apply And.intro | rfl

def certificate (b : Bond) (p := Evidence.yes) (k := day 3) : Document.Archive :=
  ⟨⟨b,early.surety,k,p⟩,early.suits,early.noSpecial⟩

def opening (a : Document.Archive) :=
  Document.read otherSheet (day 3) (day 3) otherOrigin a

theorem changed :
    opening (certificate claim)=⟨some ⟨0,10,some otherOrigin⟩,none⟩ ∧
    (opening (certificate otherOrigin)).guarantee=
      some ⟨⟨0,10,some otherOrigin⟩,10,.inProcess⟩ ∧
    (opening (certificate otherOrigin .unknown)).guarantee=none ∧
    (opening (certificate otherOrigin .yes ⟨3,1⟩)).guarantee=none ∧
    (Document.read otherSheet (day 3) ⟨3,1⟩ otherOrigin
      (certificate otherOrigin .yes ⟨3,1⟩)).guarantee=
      some ⟨⟨0,10,some otherOrigin⟩,10,.inProcess⟩ ∧
    (Document.read nine cut cut claim (certificate claim)).guarantee=
      some ⟨⟨9,1,none⟩,1,.liquidation 1⟩ ∧
    (Document.read (single 10) cut cut claim (certificate claim)).guarantee=
      some ⟨⟨10,0,none⟩,0,.paid⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Windup.Duty.Cases
