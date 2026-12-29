import Dogma.VenueKnown
import Dogma.VenueContinuousTests

set_option autoImplicit false
namespace Dogma.Venue.History.Continuous.KnownCases
open Tests (mode debt)

def born : Moment := ⟨1,0⟩
def due : Moment := ⟨6,0⟩
def deliver (a : Nat) : Case :=
  ⟨debt,born,.individual 8,.individual 10,{},.goods (.deliver a)⟩
def first : Entry :=
  let x := [deliver 10]
  ⟨61,71,born,⟨x,some ⟨born,x⟩,some ⟨born,x⟩⟩⟩
def change (xs : List Nat) : Entry := ⟨63,71,⟨3,0⟩,{facts := xs.map deliver}⟩
def run (xs : List Nat) : Span :=
  ⟨debt,first,[change xs,⟨65,71,⟨5,0⟩,{facts:=[deliver 10]}⟩,
    ⟨66,71,due,{facts:=[deliver 10]}⟩],due⟩
def several := run [20,30]
def observed := run [20]
def fixed := run [10]

theorem repeat3655 :
    valid several=true ∧ lookupAt several ⟨4,0⟩ .allChanges=some (change [20,30]) ∧
    covered mode debt born (change [20,30]).what.facts=true ∧
    inquire .quote .all false (change [20,30]).what.facts=[20,30] ∧
    site several mode ⟨4,0⟩ .allChanges=none ∧ knownAll several mode .allChanges=false ∧
    assess several mode .allChanges=.unresolved ∧
    site several mode born .allChanges=some 10 ∧ site several mode due .allChanges=some 10 := by
  repeat' first | apply And.intro | rfl

theorem moving :
    knownAll observed mode .allChanges=true ∧ knownAll observed mode .samples=false ∧
    site observed mode ⟨2,99⟩ .allChanges=some 10 ∧ site observed mode ⟨3,0⟩ .allChanges=some 20 ∧
    site observed mode ⟨4,0⟩ .allChanges=some 20 ∧ site observed mode ⟨4,0⟩ .samples=none ∧
    site observed mode ⟨5,0⟩ .allChanges=some 10 ∧ assess observed mode .allChanges=.changed 10 ∧
    knownAll (run [30]) mode .allChanges=true ∧ assess (run [30]) mode .allChanges=.changed 10 := by
  repeat' first | apply And.intro | rfl

theorem limits :
    knownAll fixed mode .allChanges=true ∧ assess fixed mode .allChanges=.preserved 10 ∧
    site fixed mode born .allChanges=some 10 ∧ site fixed mode due .allChanges=some 10 ∧
    site fixed mode ⟨0,99⟩ .allChanges=none ∧ site fixed mode ⟨6,1⟩ .allChanges=none ∧
    knownAll {fixed with performed:=⟨5,0⟩} mode .allChanges=false := by
  repeat' first | apply And.intro | rfl

theorem endsDoNotSettle :
    ¬ ∃ f : Option Nat → Option Nat → Bool, ∀ s : Span, Valid s → (
      f (site s mode born .samples) (site s mode due .samples) = true ↔ Determinate s mode) := by
  rintro ⟨f,k⟩
  have ok : f (some 10) (some 10)=true := (k observed ((valid_iff ..).mp rfl)).mpr
    ((knownAll_iff observed mode .allChanges).mp moving.1).2
  have bad := (knownAll_iff several mode .allChanges).mpr
    ⟨rfl,(k several ((valid_iff ..).mp rfl)).mp ok⟩
  have no : knownAll several mode .allChanges=false := rfl
  rw [no] at bad
  contradiction

end Dogma.Venue.History.Continuous.KnownCases
