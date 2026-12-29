import Dogma.GuaranteeReliance
set_option autoImplicit false
set_option maxHeartbeats 4700000
namespace Dogma.Guarantee.Reliance.Trial
def make (s : Intake.Dispatch) (day : Option Nat := none) :=
  let x : Delivery := ⟨s,day,[]⟩
  {x with signed:=[Issuance.sealed (copy x)]}
def sent : Intake.Dispatch := ⟨bank,bankDoc.presentation,Sent.send .dispatched 1,.prohibited,none⟩
def issued := make sent
def byHand := make {sent with step:=Sent.send .handedOver 2}
def draft := make {sent with step:=Sent.send .prepared 1}
def smaller := make {sent with text:={bank with quantity:=.fixed 90}}
def late := make sent (some 5)
def empty : Context := ⟨none,none,.unknown,.unknown,none⟩
def two : Context := ⟨some (copy issued),some (copy issued),.yes,.yes,some (copy smaller)⟩
def atTwo (x a) := report x ⟨2,1⟩ silent a

theorem control :
    result issued ⟨2,0⟩ silent=none ∧ result issued ⟨2,1⟩ silent=some (.nominal 100) ∧
    result byHand ⟨2,1⟩ silent=some (.nominal 100) ∧
    (atTwo draft two).1=(true,true,some true) ∧ (atTwo draft two).2.2.2=(none,none) ∧
    (atTwo issued empty).1=(false,false,some true) ∧
    (atTwo issued two).2.2.2=(some (copy issued),some (.nominal 100)) ∧
    result {smaller with signed:=issued.signed} ⟨3,1⟩ silent=none ∧
    result smaller ⟨3,1⟩ silent=some (.nominal 90) := by
  repeat' first | apply And.intro | rfl

theorem dated :
    sealed late ⟨2,1⟩=some (copy late) ∧
    result late ⟨2,1⟩ silent=some .outside ∧
    result late ⟨5,1⟩ silent=some (.nominal 100) ∧
    result late ⟨21,1⟩ silent=some .outside ∧
    result {late with signed:=issued.signed} ⟨5,1⟩ silent=none ∧
    (atTwo issued {two with interest:=.no}).1.2.2=some false ∧
    (atTwo issued {two with interest:=.conflict}).1.2.2=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Reliance.Trial
