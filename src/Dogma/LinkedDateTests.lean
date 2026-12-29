import Dogma.LinkedDate
set_option autoImplicit false
namespace Dogma.ExchangeTime.Linked.Tests
open DefaultTime
def portions := [remit 40 3 1 1,remit 60 7 2 2]
def buy (n : Nat) : Contract :=
  let x := fact ⟨12,8⟩ portions
  ⟨{x with principal:={x.principal with object:=.thing 7}},true,n,5⟩
def item (d : Nat) : Quality.Event :=
  ⟨⟨8,2,⟨d,1⟩,⟨8,20,10,.thing 7,100⟩⟩,1,false⟩
def extra : Contract :=
  let f := buy 100
  {f with x:={f.x with advance:={f.x.advance with paid:=portions++[remit 1 10 1 2]}}}

theorem dates :
    scheduled (buy 100) ⟨7,1⟩=some none ∧
    scheduled (buy 100) ⟨7,2⟩=some (some ⟨8,12⟩) ∧
    scheduled (buy 40) ⟨3,0⟩=some none ∧
    scheduled (buy 40) ⟨3,1⟩=some (some ⟨4,8⟩) ∧
    scheduled (buy 40) ⟨7,2⟩=some (some ⟨4,8⟩) ∧
    scheduled ⟨fact ⟨12,8⟩ portions,true,40,5⟩ ⟨7,2⟩=some (some ⟨4,8⟩) ∧
    scheduled {buy 40 with complete:=false} ⟨7,2⟩=none ∧
    scheduled (buy 101) ⟨7,2⟩=none ∧ scheduled (buy 0) ⟨7,2⟩=none ∧
    scheduled (buy 100) ⟨12,9⟩=none ∧
    scheduled extra ⟨9,1⟩=some (some ⟨8,12⟩) ∧ scheduled extra ⟨10,1⟩=none ∧
    scheduled {buy 40 with x:={(buy 40).x with principal:={(buy 40).x.principal with source:=6}}}
      ⟨7,2⟩=none := by
  repeat' first | apply And.intro | rfl

theorem oneCalendar :
    response (buy 40) (item 8) base.places .refused=some (false,true) ∧
    response (buy 100) (item 8) base.places .refused=some (false,true) ∧
    response (buy 40) (item 9) base.places .refused=none ∧
    response (buy 100) (item 9) base.places .refused=some (false,true) ∧
    response (buy 40) (item 6) base.places .refused=some (false,true) ∧
    response (buy 100) (item 6) base.places .refused=none ∧
    response (buy 100) (item 9) base.places .waiting=some (false,false) ∧
    response (buy 100) (item 9) base.places .received=none ∧
    response (buy 100) {item 9 with received:=true} base.places .received=some (true,false) ∧
    response (buy 100) {item 9 with received:=true} base.places .refused=none ∧
    response (buy 100) {item 9 with act:={(item 9).act with uid:=2}} base.places .refused=none ∧
    response (buy 100) {item 9 with place:=2} base.places .refused=none ∧
    may .with328 .explanation (atPoint (buy 40).x ⟨6,1⟩) .decline 60=true ∧
    may .with328 .explanation (atPoint (buy 40).x ⟨6,1⟩) .decline 61=false ∧
    damages .explanation (buy 40).x harm=true ∧
    may .with328 .explanation (buy 40).x .decline 1=false := by
  repeat' first | apply And.intro | rfl
def withTape (f : Contract) (xs : List (Item Delivery)) :=
  {f with x:={f.x with advance:={f.x.advance with paid:=xs}}}

theorem sameView (f xs ys t)
    (h : tape (withTape f xs) t=tape (withTape f ys) t) :
    scheduled (withTape f xs) t=scheduled (withTape f ys) t := by
  simp only [scheduled,permitted,h]
  rfl

def later := withTape (buy 100) [remit 40 3 1 1,remit 60 8 2 2]
theorem alternatives :
    tape (buy 100) ⟨7,1⟩=tape later ⟨7,1⟩ ∧
    scheduled (buy 100) ⟨7,1⟩=some none ∧ scheduled later ⟨7,1⟩=some none ∧
    scheduled (buy 100) ⟨8,2⟩=some (some ⟨8,12⟩) ∧
    scheduled later ⟨8,2⟩=some (some ⟨9,13⟩) ∧
    scheduled (withTape (buy 100) [remit 40 3 1 1]) ⟨8,2⟩=some none ∧
    due .explanation (atPoint (buy 100).x ⟨6,1⟩)=true ∧
    due .explanation {(atPoint (buy 100).x ⟨6,1⟩) with agreedLast:=some 6}=false ∧
    due .independent (atPoint (buy 100).x ⟨6,1⟩)=false := by
  repeat' first | apply And.intro | rfl

end Dogma.ExchangeTime.Linked.Tests
