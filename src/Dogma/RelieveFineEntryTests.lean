import Dogma.RelieveFineEntry
import Dogma.RelieveOnlyPenaltyTests
set_option autoImplicit false
set_option maxHeartbeats 15500000
set_option maxRecDepth 21000
namespace Dogma.Redress.Cap.Relieve.OnlyPenalty.Check
open Relieve.Tests (occurrence priorDate laterDate policy)

def limited (t : Moment) : Case := {redated lone t with penalty:=some 17}

def substitute (h : Case) (b : Bond) : Case :=
  let i := {h.file.entry.incident with debt:=b}
  let f := {h.file with entry:={h.file.entry with incident:=i},facts:={h.file.facts with breach:=i}}
  {h with file:=f,title:={h.title with obligation:=b},suit:={h.suit with obligation:=b,asked:=b.answer}}

def zero (t : Moment) := substitute (limited t) {principal lone with units:=0}
def wrong (t : Moment) := substitute (limited t) {principal lone with conduct:=.abstain}

theorem neither (t : Moment) (e : Evidence) (r v p) :
    inspect (zero t) e r v p=none ∧ inspect (wrong t) e r v p=none := by
  constructor
  · apply exclude
    intro q
    have a : 0<0 := q.2.1
    exact (Nat.lt_irrefl 0) a
  · apply exclude
    intro q
    rcases q.2.2 with x|x
    · have a : Mode.abstain=.doAct := x.1
      contradiction
    · have a : Redress.Breach.missing=.forbidden := x.2
      contradiction

theorem retained :
    ask (limited priorDate)=some ⟨0,60,true,false,true⟩ ∧
    ask (limited occurrence)=none ∧ ask (limited laterDate)=some ⟨0,17,true,false,false⟩ ∧
    ask (limited laterDate) .unknown=none ∧ ask (limited laterDate) .conflict=none ∧
    ask {limited laterDate with vote:=.no}=some ⟨0,60,true,false,false⟩ ∧
    ask (zero laterDate)=none ∧ ask (wrong priorDate)=none := by
  repeat' first | apply And.intro | rfl

def mixed (t : Moment) := {limited t with losses:=true}
theorem separated :
    ask (mixed laterDate)=none ∧
    partFine (mixed priorDate) .yes .yes policy=some 60 ∧
    partFine (mixed laterDate) .yes .yes policy=some 17 ∧
    partFine (mixed laterDate) .yes .unknown policy=none ∧
    partFine (mixed laterDate) .yes .no policy=none ∧
    partFine (mixed occurrence) .yes .yes policy=none ∧
    partFine (limited laterDate) .yes .unknown policy=some 17 ∧
    partFine (wrong laterDate) .yes .yes policy=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Cap.Relieve.OnlyPenalty.Check
