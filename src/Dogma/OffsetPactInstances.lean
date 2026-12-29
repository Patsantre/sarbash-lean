import Dogma.OffsetHearingTests
set_option autoImplicit false
namespace Dogma.Offset.Pact.Trials
open Hearing.Examples
def subjects (deal : Nat) (o : Object) : Assets :=
  let f := sheet (difference true).d
  ⟨{f.passive with b:={f.passive.b with key:=7}},
   {f.active with b:={f.active.b with key:=7,deal:=deal,object:=o}}⟩
def price := subjects 39 (.money 9)
def work := subjects 59 (.work 3)
def text : Terms := ⟨91,7,7,617,1,atDay 3⟩
def check (pair : Assets) (a := price) (b := price)
    (v := text) (t := atDay 3) :=
  settlement ⟨pair,text,[(1,text,a),(2,v,b)],true,false,true⟩ t
theorem identified :
    check price=some ⟨583,2⟩ ∧ check price price price text (atDay 2)=none ∧
    check work=none ∧ check (subjects 39 (.work 3))=none ∧
    check (subjects 59 (.money 9))=none ∧
    check price price work=none ∧ check price work price=none ∧
    check price price price {text with active:=618}=none ∧
    check work work work=some ⟨583,2⟩ ∧
    check (subjects 17 (.money 9)) (subjects 17 (.money 9)) (subjects 17 (.money 9))=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Pact.Trials
