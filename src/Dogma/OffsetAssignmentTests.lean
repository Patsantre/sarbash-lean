import Dogma.OffsetTwoExceptions
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Dogma.Offset.Triangle.ByAssignment
open Cession

namespace Check
open Forms Trials
set_option maxRecDepth 20000
def other (x : Basis) :=
  {prepay with price:={prepay.price with event:={prepay.price.event with cause:=x}}}
def read (f : File) (v := Cut.View.realBefore) (limit := 40) (u := Scope.contract) :=
  (file u {view:=v} f (statement limit) (day 20) (day 20)).map fun h =>
    h.map fun x => (x.1.prior.b.units,x.2.left,x.2.counter,x.2.net)
def mixed (x : Basis) :=
  let f := other x
  (consult .contract {} f (day 20),read f,(read f .realBefore 40 .analogous).toOption.bind
    fun y => y.map fun z => z.2.2.2)
def due (basis arose mat : Nat) (v : Cut.View) :=
  let f := {Forms.file basis arose mat 60 10 with mayPay:=true}
  (consult .contract {view:=v} f (day 20)).toOption

theorem nature :
    read prepay=.ok (some (30,20,10,40)) ∧
    read prepay .realBefore 80=.ok (some (30,10,0,50)) ∧
    read prepay .realBefore 0=.ok none ∧
    read deal=.ok none ∧
    read {prepay with freeBefore:=false}=.ok none ∧
    read deal .words322=.ok (some (30,20,10,40)) ∧
    read {prepay with price:={prepay.price with permitted:=false}}=.error .unconfirmedTransfer ∧
    mixed (.inheritance 30 true)=(.error .otherBasis,.error .otherBasis,some 40) ∧
    mixed (.reorganization 30 true 7)=(.error .otherBasis,.error .otherBasis,some 40) ∧
    mixed (.court true true 30 7)=(.error .otherBasis,.error .otherBasis,some 40) ∧
    mixed (.statute true true 30 60)=(.error .otherBasis,.error .otherBasis,some 40) := by
  repeat' first | apply And.intro | rfl
theorem notice :
    due 9 9 9 .realBefore=some .yes ∧ due 9 10 0 .realBefore=some .no ∧
    due 9 10 0 .codeStrict=some .yes ∧ due 9 11 0 .realBefore=some .no ∧
    due 9 11 0 .list321=some .yes ∧ due 10 11 0 .words322=some .yes ∧
    due 10 11 0 .list321=some .no ∧ due 9 9 10 .words322=some .no ∧
    consult .contract {} (alternative [] false) (day 20)=.ok .unknown ∧
    consult .contract {} {prepay with available:=.no} (day 20)=.ok .no := by
  repeat' first | apply And.intro | rfl
end Check
end Dogma.Offset.Triangle.ByAssignment
