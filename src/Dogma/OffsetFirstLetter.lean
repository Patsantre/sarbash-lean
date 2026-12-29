import Dogma.AssignmentPostingTests
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 25000

namespace Dogma.Offset.Triangle.ByAssignment.Current.FirstLetter
open Cut Verified
def printed : Cut.Reading := {view:=.list321}

theorem strict (a u t) :
    screen printed a (.received u) t=.yes ↔
      ordered a=true ∧ current a t=true ∧ u.through t=true ∧
      Prior a.term u ∧ a.basis.earlier u=true := by
  simp [pass,printed,Origin]

theorem sameLetter (v : Policy) (r) (f : File) (n t cut s z u) (variant : v.law=printed)
    (received : Cut.boundary f.mail f.price.event.move t = .received u)
    (ok : report v r f n t cut=.ok (.posted s z)) :
    (Cut.At f.mail f.price.event.move t u ∧
      ∀ d, Cut.At f.mail f.price.event.move t d → u.through d=true) ∧
    f.basis.earlier u = true ∧ Prior f.counter.term u ∧
    f.arose.through t=true ∧ n.what.received=some t := by
  have line := (book_iff ..).mp ((posted_iff ..).mp ok).2.2.2.2
  obtain ⟨_,letter,legal,_⟩ := line.2.2.1
  rw [variant,received] at legal
  have g := ((timing_iff ..).mp legal).1.resolve_right (by intro k;cases k.1)
  obtain ⟨_,now,_,period,basis⟩ := (strict ..).mp g
  exact ⟨((Cut.date ..).mp received).2.2,basis,period,((Bool.and_eq_true ..).mp now).1,letter⟩

open Forms Trials Verified.Trial
def first (base event : Moment) (term : Term) : File :=
  {prepay with basis:=base, arose:=event, counter:={prepay.counter with term:=term}, mail:=mail [letter 20 ⟨10,4⟩,letter 20 ⟨10,2⟩,letter 40 ⟨10,0⟩]}

def count (f : File) (v : View := .list321) :=
  net f (statement 40) {} {law:={view:=v}}

theorem casesOfDate :
    let early : Moment := ⟨10,1⟩
    let endAt : Moment := ⟨10,2⟩
    let late : Moment := ⟨10,3⟩
    count (first early early (.on early)) = .ok 40 ∧
    count (first early early (.on endAt)) = .ok 0 ∧
    count (first early early (.on late)) = .ok 0 ∧
    count (first early early .missing) = .ok 40 ∧
    count (first early early .demand) = .ok 40 ∧
    count (first endAt endAt .demand) = .ok 0 ∧
    count (first endAt endAt .demand) .words322 = .ok 40 ∧
    count (first early early (.on endAt)) .words322 = .ok 0 ∧
    count (first early late .demand) = .ok 40 ∧
    count (first early late .demand) .realBefore = .ok 0 := by
  repeat' first | apply And.intro | rfl

end Dogma.Offset.Triangle.ByAssignment.Current.FirstLetter
