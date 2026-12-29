import Dogma.MaintenanceDossier
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Dogma.Maintenance.Ordinary

namespace Examples
def ctx : Context := ⟨⟨1,4,1⟩,⟨1,4,1⟩,⟨1,0⟩,⟨4,0⟩,⟨4,1⟩,.yes⟩
def result (z : Facts) (i := ctx) := (decideStep z i).map Prod.snd
def self := {f with bond:={f.bond with creditor:=10}}
def zero := {f with newIndex:=0}
def fifty := support 50 101

theorem distinction :
    calculate {} self=.factsMissing ∧
    calculate {} zero=.factsMissing ∧
    Periods.projected zero Periods.bankCase 10=none ∧
    Periods.projected {f with newIndex:=90} Periods.bankCase 10=
        some (Periods.accounts 100 10) ∧
    Periods.projected f Periods.bankCase 10=some (Periods.accounts 110 10) ∧
    result self=[.unsuitable] ∧ result zero=[.unsuitable] ∧
    result f=[.raised ⟨11000,100⟩] ∧
    result f {ctx with next:={ctx.next with locality:=8}}=[.unsuitable] ∧
    result f {ctx with next:={ctx.next with scale:=10}}=[.unsuitable] ∧
    result f {ctx with cut:=⟨3,0⟩}=[.unsuitable] ∧
    result f {ctx with force:=.unknown}=[.absent,.raised ⟨11000,100⟩] ∧
    result f {ctx with force:=.conflict}=[] ∧
    result {f with differentLaw:=.unknown}=[.raised ⟨11000,100⟩,.byException] ∧
    result {f with legallyEstablished:=.conflict}=[] := by
  repeat' first | apply And.intro | rfl

theorem objections :
    result {f with citizen:=false,differentLaw:=.yes}=[.outside] ∧
    result {targeted with differentLaw:=.yes}=[.outside] ∧
    result {targeted with differentLaw:=.unknown}=[.outside,.outside] ∧
    result {f with differentLaw:=.yes}=[.byException] ∧
    result {f with differentLaw:=.yes} {ctx with force:=.unknown}=[.absent,.byException] ∧
    result {self with differentLaw:=.yes}=[.unsuitable] ∧
    result {f with bond:={f.bond with units:=0},differentLaw:=.yes}=[.unsuitable] ∧
    result {f with differentLaw:=.conflict}=[] := by
  repeat' first | apply And.intro | rfl

theorem half :
    result fifty=[.raised ⟨5050,100⟩] ∧
    calculate {} fifty=.precision ∧
    (portion fifty).integer=50 ∧ (portion fifty).remaining=50 ∧
    50*(portion fifty).parts < (portion fifty).amount ∧
    (portion fifty).amount < 51*(portion fifty).parts ∧
    result {fifty with waiver:=true,laterUse:=3,creditorAct:=true}=[.raised ⟨5050,100⟩] ∧
    calculate {} (multiply (support 80 125) 2)=.increased 100 ∧
    calculate {} (support 80 125)=.increased 100 := by
  decide
end Examples
end Dogma.Maintenance.Ordinary
