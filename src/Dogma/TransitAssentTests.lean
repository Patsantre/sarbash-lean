import Dogma.TransitAssent
import Dogma.PropertyExamples

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
namespace Dogma.Substitute.Receipt.Property.Transit.Tests
open Dogma.Substitute.Receipt.Property.Tests

def sent (f : File) (t : Moment) : File :=
  {f with trace := {f.trace with dispatched := {f.trace.dispatched with time := t}}}
def early (f : File) := sent f ⟨1,99⟩
def chosen (f : File) (t : Moment) : File :=
  let q := {f.offer with atTime := t}
  {f with offer := q, library := [q]}
def thingAt (f : File) := record since Property.Tests.original f none opening [spare]
def rightAt (f : File) := record since Property.Tests.original f (some gift) presented [spare]

theorem repeat3614 :
    post since Property.Tests.original (early note) (some gift) presented [spare] received=none ∧
    post since Property.Tests.original (early chattel) none opening [spare] received=none ∧
    rightAt (early note) eve=some ⟨none,presented⟩ ∧
    rightAt (early note) received=some ⟨some received,afterGift⟩ ∧
    thingAt (early chattel) eve=some ⟨none,opening⟩ ∧
    thingAt (early chattel) received=some ⟨some received,afterCash⟩ ∧
    thingAt (early cash) received=some ⟨some received,afterCash⟩ ∧
    post since Property.Tests.original (sent note ⟨2,0⟩) (some gift) presented [spare] received =
      rightAt (sent note ⟨2,0⟩) received := by
  repeat' first | apply And.intro | rfl

theorem refusals :
    thingAt (chosen (early cash) received) received=some ⟨some received,afterCash⟩ ∧
    thingAt (chosen (early cash) ⟨5,1⟩) received=none ∧
    thingAt (sent cash ⟨5,1⟩) received=none ∧
    thingAt {(early cash) with votes:=[⟨10,103⟩]} received=none ∧
    thingAt {(early cash) with trace:=(early chattel).trace} received=none ∧
    thingAt (early note) received=none ∧
    record since Property.Tests.original (early note) (some {gift with move:={gift.move with date:=eve}})
      presented [spare] received=none := by
  repeat' first | apply And.intro | rfl

theorem spent (c : Bond) (h : c.key=Property.Tests.original.key) (s u : Moment)
    (f : File) (a : Option Closing.Assignment) (xs : List Bond) :
    record s c f a afterGift xs u=none ∧ post s c f a afterGift xs u=none := by
  have ok : record since Property.Tests.original (early note) (some gift) presented [spare] received =
      some ⟨some received,afterGift⟩ := rfl
  exact Transit.noReplay ok rfl s c h f a xs u

end Dogma.Substitute.Receipt.Property.Transit.Tests
