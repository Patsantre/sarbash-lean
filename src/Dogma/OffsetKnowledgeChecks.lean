import Dogma.OffsetKnowledge
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 22000
namespace Dogma.Offset.Public
open Revision

namespace Knowledge.Sample

def date (x : Packet) (d k : Nat) : Packet :=
  let e := x.entry
  let f := e.base.offsets
  let g := {f with statements:=fun n =>
    (f.statements n).map fun s => {s with known:=⟨d,k⟩}}
  {x with entry:={e with base:={e.base with offsets:=g}}}

def score (x : Packet) (d k : Nat) :=
  let y := date x d k
  let get (m : Meaning) := (inspect m {} y Integrated.strict).2.map (·.net)
  (Boundary.booked y |>.1, get .papers, get .dispatched, get .delivery)

def full (x : Packet) (o : Option Nat) : Prop :=
  score x 0 0 = (o,some 60,none,none) ∧
  score x 8 0 = (o,some 60,none,none) ∧
  score x 8 1 = (o,some 60,some 60,none) ∧
  score x 10 0 = (o,some 60,some 60,none) ∧
  score x 10 1 = (o,some 60,some 60,some 60) ∧
  score x 10 3 = (o,some 60,some 60,some 60) ∧
  score x 10 4 = (none,none,none,none)

theorem timing : full Boundary.ordinaryFile (some 60) ∧ full proper none := by
  unfold full
  repeat' first | apply And.intro | rfl

theorem late :
    score (Boundary.test proper 1 4) 10 1 = (none,none,none,none) ∧
    score (Boundary.test Boundary.ordinaryFile 1 4) 10 1 = (none,none,none,none) ∧
    score (Boundary.test proper 1 3) 10 2 = (none,some 60,some 60,none) ∧
    score (Boundary.test proper 1 3) 10 3 = (none,some 60,some 60,some 60) := by
  repeat' first | apply And.intro | rfl

end Knowledge.Sample
end Dogma.Offset.Public
