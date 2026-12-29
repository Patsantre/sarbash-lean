import Dogma.PublicOffset
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4200000
namespace Dogma.Offset.Public
open Revision

theorem constantClock (u : Packet) (m : Obligations.Surety.Moment) :
    (convert m).through (asOf u)=true ↔ (Compare.A.atEvent u.posting).before m=false := by
  exact Clock.throughEvent (convert m) u.posting

theorem recorded (v u p b) (ok : (review v u p).2=some b) :
    (Clock.fromLife u.opening).through u.pair.notice.time=true ∧
    ∃ s, (file u).statements u.pair.notice.uid=some s ∧
      (Compare.A.atEvent u.posting).before s.known=false ∧
      s.received.map convert=u.pair.notice.what.received := by
  obtain ⟨⟨_,_,_,a,_⟩,⟨_,s,_,h,_,⟨_,_,_,k,d,_⟩⟩,_⟩ := (public_iff ..).mp ok
  exact ⟨a,s,h,(constantClock ..).mp d,k⟩

namespace Boundary
def test (x : Packet) (known arrival : Nat) (start := 1) :=
  let e := x.entry
  let d := e.base.offsets
  let f := {d with statements:=fun n => (d.statements n).map fun r =>
    {r with known:=⟨10,known⟩,received:=some ⟨10,arrival⟩}}
  let q := x.pair
  let n := q.notice
  let first := {x.opening with day:=start}
  let h := e.base.story
  let story := {h with raw:={h.raw with events:=[first,x.posting]}}
  {x with
    opening:=first
    entry:={e with base:={e.base with offsets:=f,story:=story}}
    pair:={q with notice:={n with what:={n.what with received:=some ⟨10,arrival⟩}}}}
def ordinaryFile := dossier ordinary 10 true
def booked (u : Packet) := ((review {} u Integrated.strict).1.toOption.map fun z =>
  z.answer.principal.book.offset,(validate {} u).map (·.net))



theorem edge :
    booked (test ordinaryFile 3 1)=(some 60,some 60) ∧
    booked (test ordinaryFile 1 3)=(some 60,some 60) ∧
    booked (test ordinaryFile 3 3)=(some 60,some 60) ∧
    booked (test ordinaryFile 1 4)=(none,none) ∧
    booked (test ordinaryFile 4 1)=(none,none) ∧
    booked (test proper 3 3)=(none,some 60) ∧
    booked (test proper 3 4)=(none,none) ∧
    booked (test proper 4 3)=(none,none) ∧
    booked (test ordinaryFile 3 3 8)=(some 60,none) ∧
    booked (test proper 3 3 8)=(none,none) ∧
    strip (test proper 3 3 8)=false := by
  repeat' first | apply And.intro | rfl
end Boundary
end Dogma.Offset.Public
