import Dogma.WireExactClaim
import Dogma.HolderCoincidenceTests

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 18000
namespace Dogma.Plural.HolderCoincidence.Exact.Trials
open Active External
open Active.Trials (wire)
open HolderCoincidence.Tests (five seven tie whole)
def third := wire 33 20 3 10 4
def series (n : Nat) (ws := [five,seven,third]) : Record :=
  let x := tie.r.x
  {tie with r:={tie.r with x:={x with c:=External.Tests.sides n, cash:=ws}}}
def fixed := series 14
def switched := [seven,five,third]
def paid (b : Record) (ys : List Wire) :=
  [31,32,33].map (credited b.r ys 20)
def correct : Payout.Answer :=
  ⟨⟨15,14,0,0⟩,some (.ordinary ⟨⟨14,2⟩,[11],⟨14,2⟩,⟨14,2⟩⟩)⟩

theorem simultaneous :
    inspect fixed = none ∧
    read fixed = some correct ∧
    read (series 14 switched) = some correct ∧
    paid fixed (rows fixed.r) = [5,7,2] ∧ paid fixed switched = [5,7,2] ∧
    (recourse fixed 11).bind Ratio.integer = some 7 ∧
    recourse fixed 10 = none ∧ read tie = some whole := by
  repeat' first | apply And.intro | rfl

theorem every (ys) (h : Within (rows fixed.r) ys) :
    answer fixed.r ys = correct ∧ paid fixed ys = [5,7,2] := by
  have p := ((read_iff fixed correct).mp rfl).2.2 ys h
  refine ⟨p.1,?_⟩
  change [credited fixed.r ys 20 five.uid, credited fixed.r ys 20 seven.uid,
    credited fixed.r ys 20 third.uid] = _
  have e := p.2 20 (.head _)
  rw [e five (.head _),e seven (.tail _ (.head _)),e third (.tail _ (.tail _ (.head _)))]
  rfl

def disputed := series 11
def early := series 14 [five,seven,{third with time:=five.time}]
theorem collision :
    header disputed = true ∧ header early = true ∧
    book disputed.r switched = book disputed.r (rows disputed.r) ∧
    paid disputed (rows disputed.r) = [5,6,0] ∧ paid disputed switched = [4,7,0] ∧
    read disputed = none ∧ read early = none ∧
    read {fixed with timing:=.unresolved} = none ∧
    read {fixed with dependenciesKnown:=.unknown} = none ∧
    read {fixed with edges:=[(31,32)]} = none ∧
    read {fixed with edges:=[(32,33)]} = some correct := by
  repeat' first | apply And.intro | rfl

theorem counter :
    read (series 14 [five,seven,wire 33 99 3 10 4]) = none ∧
    read (series 14 [five,seven,{third with uid:=31}]) = none ∧
    read (series 14 [five,seven,wire 33 20 3 10 4 11]) =
      some ⟨⟨12,12,2,0⟩,none⟩ ∧
    read (series 14 [five,seven]) = some ⟨⟨12,12,0,2⟩,none⟩ ∧
    read (series 14 [third,five,seven]) = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Plural.HolderCoincidence.Exact.Trials
