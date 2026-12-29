import Dogma.InsolventNet
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Plural.ShareBack.Fraction.Insolvent.Trial
open Pair (wire)

def view (es : List Passive.Step) (p : Person := 11) :=
  (net (book es) endAt endAt p).map fun l =>
    (l.gone.extinguished,l.whole.integer,(openPart l).integer,(beyond l).integer)
def fraction (es : List Passive.Step) :=
  (net (book es) endAt endAt 11).map fun l => (l.gone,l.whole,openPart l,beyond l)
def old (es : List Passive.Step) :=
  (ShareBack.Trials.atEight es).map fun l =>
    (l.failed.openAmount,some l.newTotal,some l.claim.openAmount,some l.claim.extra)

theorem equalRisk :
    view []=some (400,some 600,some 600,some 0) ∧ view []=old [] ∧
    view [] 10=none ∧ view [] 12=none ∧ view [] 20=none ∧
    view [wire 4 11 10 100]=some (400,some 600,some 500,some 0) ∧
    view [wire 7 11 10 100]=view [wire 4 11 10 100] ∧
    view [wire 4 12 10 100,wire 5 11 10 100]=some (300,some 550,some 450,some 0) ∧
    view [wire 4 12 10 100,wire 7 11 10 100]=old [wire 4 12 10 100,wire 7 11 10 100] ∧
    view [wire 4 12 10 100,wire 5 11 10 100,wire 7 11 10 450]=some (300,some 550,some 0,some 0) ∧
    view [wire 4 12 10 100,wire 5 11 10 100,wire 7 11 10 500]=some (300,some 550,some 0,some 50) := by
  repeat' first | apply And.intro | rfl

theorem amounts :
    view [wire 4 12 10 399]=some (1,none,none,some 0) ∧
    fraction [wire 4 12 10 399,wire 5 11 10 100]=some (⟨400,399,1⟩,⟨801,2⟩,⟨601,2⟩,⟨0,2⟩) ∧
    fraction [wire 4 12 10 399,wire 7 11 10 401]=some (⟨400,399,1⟩,⟨801,2⟩,⟨0,2⟩,⟨1,2⟩) ∧
    view [wire 4 12 10 400]=some (0,some 400,some 400,some 0) ∧
    view [wire 4 12 10 401]=none ∧
    view [wire 5 11 10 401]=none ∧ view [wire 6 11 10 401]=none ∧
    view [wire 7 11 10 401]=some (400,some 600,some 199,some 0) ∧
    view [wire 5 11 10 399,wire 7 11 10 201]=some (400,some 600,some 0,some 0) ∧
    view [wire 7 11 20 600]=view [] ∧ view [wire 7 20 10 600]=view [] ∧
    view [wire 7 11 10 100,wire 7 11 10 100]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.ShareBack.Fraction.Insolvent.Trial
