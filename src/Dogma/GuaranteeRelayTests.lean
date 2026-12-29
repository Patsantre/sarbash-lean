import Dogma.GuaranteeRelay
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 16000
namespace Dogma.Guarantee.Revision.Relay.Tests
open Certificate Redraft

def send (i : Person) : Intake.Dispatch :=
  ⟨bank,bankDoc.presentation,Sent.send .handedOver i,.prohibited,none⟩
def pass (m : MediumOfWriting) (who : Person) : File :=
  let d := send who
  let p := original d m
  ⟨d,m,if m=.paper then some 3 else none,p,[⟨p,3,.pact 3 1,true⟩],.yes,
     if who=2 then some ⟨2,1,⟨4,1⟩,p⟩ else none⟩
def direct := pass .paper 1
def relay := pass .paper 2
def mail := pass .electronic 1
def amended (n : Nat) : Amendment :=
  ⟨edition direct,6,{withdrawal with action:=.set n},.replacement (changeSum bank n)⟩
def test (x : File) (v : Reach) (a : Option ConsentOfPrincipal := none) :=
  change x (amended 120) 100 [9] ⟨amended 120,letter⟩ ⟨15,2⟩ v a
def leg : Leg := ⟨2,1,⟨4,1⟩,relay.copy⟩

theorem routes :
    delivered direct ⟨3,1⟩=true ∧ delivered relay ⟨3,1⟩=false ∧
    delivered relay ⟨4,1⟩=false ∧ delivered relay ⟨4,2⟩=true ∧
    delivered mail ⟨3,1⟩=true ∧
    test {direct with signature:=some 2} .purpose=none ∧
    test {direct with signature:=none} .purpose=none ∧
    test {mail with certify:=direct.certify} .purpose=none ∧
    test {mail with inventory:=.conflict} .purpose=none ∧
    test {relay with onward:=none} .purpose=none ∧
    test {relay with onward:=some {leg with author:=3}} .purpose=none ∧
    test {relay with onward:=some {leg with recipient:=4}} .purpose=none ∧
    test {relay with onward:=some {leg with atTime:=⟨2,1⟩}} .purpose=none ∧
    test {relay with onward:=some {leg with
      copy:={leg.copy with text:={leg.copy.text with quantity:=some (.fixed 101)}}}} .purpose=none := by
  repeat' first | apply And.intro | rfl

theorem price :
    test direct .purpose=some ⟨120,some 100⟩ ∧ test direct .words=some ⟨120,none⟩ ∧
    test relay .words=some ⟨120,some 100⟩ ∧ test mail .purpose=some ⟨120,some 100⟩ ∧
    test relay .words (some ⟨amended 120,ok⟩)=some ⟨120,some 110⟩ ∧
    test relay .words (some ⟨amended 119,ok⟩)=none ∧
    test direct .purpose (some ⟨amended 120,{ok with principal:=4}⟩)=some ⟨120,some 100⟩ ∧
    change direct (amended 120) 100 [9] ⟨amended 119,letter⟩ ⟨15,2⟩ .purpose none=none ∧
    change direct (amended 120) 100 [] ⟨amended 120,letter⟩ ⟨15,2⟩ .purpose none=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Revision.Relay.Tests
