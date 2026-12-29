import Dogma.FutureDraft
import Dogma.FutureDescriptionTests


set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36000
namespace Dogma.Cession.Prospect.FutureDescription.Draft.Cases
open Individual Named.General.Sums Replay Tests

def f : File := ⟨wait8,some 7,[],true,[original clause],true⟩
def plain := original (.words {seller:=3} .nominal .live)
def due (dayNo := 1) : Origin := ⟨3,7,day dayNo⟩

theorem signing :
    rule {f with versions:=[]} = .ok () ∧
    examine {f with versions:=[]} = .stop (.fails .missing) ∧
    examine {f with versions:=[plain]} = .stop (.fails .empty) ∧
    examine {f with versions:=[original .onlyLive]} = .ok .onlyLive ∧
    examine {f with versions:=[uncertain]} = .stop (.ask .assent) ∧
    examine {f with versions:=[added]} = .stop (.fails .missing) ∧
    examine {f with versions:=[original clause,added]} = .ok clause ∧
    examine {f with versions:=[original clause,wrong]} = .stop (.ask .versions) ∧
    examine {f with versions:=[],textComplete:=false} = .stop (.ask .original) ∧
    examine f = .ok clause := by
  repeat' first | apply And.intro | rfl

theorem boundaries :
    rule {f with project:=none} = .stop (.ask .source) ∧
    rule {f with sourcesComplete:=false} = .stop (.ask .origin) ∧
    rule {f with sources:=[due 0]} = .stop .outside ∧
    rule {f with sources:=[due 1]} = .stop (.ask .chronology) ∧
    rule {f with sources:=[due 0,due 1]} = .stop (.ask .chronology) ∧
    rule {f with sources:=[⟨4,7,day 0⟩,⟨3,8,day 0⟩,due 2]} = .ok () := by
  repeat' first | apply And.intro | rfl

theorem twoCompletions :
    Prospective f ∧ Continuation f (registered 6) ∧ Continuation f (registered 9) ∧
    compareLimits (registered 6) = (late,Tests.yes) ∧ portion (registered 6) = moved ∧
    compareLimits (registered 9) = (late,late) ∧ portion (registered 9) = none := by
  refine ⟨(rule_iff _).mp rfl,?_,?_,rfl,rfl,rfl,rfl⟩ <;>
    exact ⟨rfl,rfl,rfl,rfl⟩

def price100 := Way.words {seller:=3,deal:=some 31,quantity:=some 100} .outstanding .live
def intent : File :=
  ⟨{id:=90,seller:=3,buyer:=6,agreed:=day 1,waitUntil:=some (day 5)},
    some 31,[],true,[⟨90,day 1,none,some true,price100⟩],true⟩
def a := Factory.bill ⟨201,31,day 3,⟨17,1,3,2,1,100,day 12⟩⟩
def c := {a with born:=⟨4,1⟩,right:={a.right with b:={a.right.b with key:=18}}}
def firstCash : Item Delivery := ⟨301,31,day 4,⟨17,2,3,.money 1,23⟩⟩
def later (z : Sale) (xs : List Sale) : Input :=
  ⟨intent.terms,some (day 3),z,intent.versions,true,none,known xs [firstCash],day 7⟩
def received (z : Sale) (xs : List Sale) (r : Limit) :=
  (title (later z xs) r ⟨day 5,true,100⟩).map fun u =>
    (u.part.acquired.b.key,u.part.acquired.b.units)



theorem localOnly :
    examine intent = .ok price100 ∧
    Continuation intent (later a [a]) ∧ Continuation intent (later c [a,c]) ∧
    received a [a] .birth = some (17,77) ∧
    received a [a,c] .birth = some (17,77) ∧ received c [a,c] .birth = some (18,100) ∧
    received a [a,c] .transfer = none ∧ received c [a,c] .transfer = some (18,100) := by
  refine ⟨rfl,⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

end Dogma.Cession.Prospect.FutureDescription.Draft.Cases
