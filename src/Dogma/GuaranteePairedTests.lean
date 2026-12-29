import Dogma.GuaranteePairedTitle
import Dogma.GuaranteeCertificateTests
set_option autoImplicit false
set_option maxHeartbeats 6900000
set_option maxRecDepth 18000
namespace Dogma.Guarantee.Match.Title.Tests
open Assignee.Tests (edition side pack posted control cut)
def right : Cession.Right := ⟨builder,.ordinary,⟨⟨7,1⟩,none,none⟩⟩
def move : Cession.Move := ⟨1,7,11,2,1,4,⟨14,2⟩⟩
def original : Deal := ⟨right,move,⟨1,4,true,true,100⟩,true,Guarantee.order,
    edition bank .withConsent,side,[Certificate.Trials.mark]⟩
def propose (x : Deal) (a : Person := 4) (p : Person := 4) (id : Key := 6) :=
  (run x control (pack a) {posted p 40 with uid:=id} cut).map fun z =>
    (z.1.acquired.b.creditor,z.1.acquired.b.units,z.2)
def accepted := some (4,100,4,60,60,40)
def changed (c : Obligations.IndependentGuarantee.AssignmentClause) : Deal :=
  let e := edition bank c
  {original with edition:=e,marks:=[Certificate.Trials.attest (Certificate.fromEdition e)]}
def without := {side with assent:=none}

theorem simultaneous :
    propose original=accepted ∧ propose original 4 1=none ∧ propose original 1 4=none ∧
    propose original 4 4 1=none ∧ propose original 4 4 8=none ∧
    propose {original with source:={move with date:=⟨14,1⟩}}=none ∧
    propose {original with source:={move with date:=⟨14,3⟩}}=none ∧
    propose {original with source:={move with next:=5},pact:={original.pact with toParty:=5}}=none ∧
    propose {original with source:={move with key:=12}}=none ∧
    propose {original with pact:={original.pact with willGive:=false}}=none ∧
    propose {original with pact:={original.pact with quantity:=99}}=none ∧
    propose {original with permitted:=false}=none := by
  repeat' first | apply And.intro | rfl

theorem consent :
    propose (changed .prohibited)=none ∧
    propose {original with side:=without}=none ∧
    propose {changed .withoutConsent with side:=without}=accepted ∧
    propose {original with edition:=edition bank .withoutConsent,side:=without}=none ∧
    propose {original with side:={side with assent:=some (grant 3)}}=none ∧
    propose {original with side:={side with assent:=some {grant 2 with deal:=7}}}=none ∧
    propose {original with side:={side with assent:=some {grant 2 with guarantor:=2}}}=none ∧
    propose {original with primary:={right with char:=.maintenance}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Match.Title.Tests
