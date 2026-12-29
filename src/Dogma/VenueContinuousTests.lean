import Dogma.VenueContinuous

set_option autoImplicit false
namespace Dogma.Venue.History.Continuous.Tests
def mode : Reading := ⟨.quote,.all,false⟩
def day (d : Nat) : Moment := ⟨d,1⟩
def debt : Bond := ⟨81,71,61,.agreement,1,2,.doAct,.thing 7,100⟩
def ship (a : Nat) : Case :=
  ⟨debt,day 3,.individual 8,.individual 10,{},.goods (.deliver a)⟩


def viewOf (c : Case) (t : Moment) : Option View := some ⟨t,[c]⟩
def initial (c : Case) : Frame := ⟨[c],viewOf c c.born,viewOf c c.born⟩
def sampleAt (b : Bond) (d : Nat) (xs : List Case) : Entry :=
  ⟨d,b.deal,day d,{facts := xs}⟩
def spanOf (c : Case) (xs : List Entry) : Span :=
  ⟨c.claim,⟨3,c.claim.deal,c.born,initial c⟩,xs,day 12⟩
def logOf (xs : List Entry) := spanOf (ship 10) xs
def dropAt (d a : Nat) := sampleAt debt d [ship a]
def path (middle : Nat) :=
  logOf ([4,5,6,7,8,9,10,11,12].map fun d =>
    dropAt d (if 5 ≤ d ∧ d < 9 then middle else 10))
def flat := path 10
def back := path 20
def endsOnly := logOf [dropAt 12 10]
def unknownMid := logOf [sampleAt debt 5 [ship 10, ship 20],dropAt 12 10]

def turns := logOf [dropAt 5 20,dropAt 9 10,dropAt 12 10]

theorem ends :
    examine endsOnly mode = .preserved 10 ∧
    assess endsOnly mode .samples = .unresolved ∧
    assess endsOnly mode .allChanges = .preserved 10 ∧
    Throughout endsOnly mode 10 ∧
    assess turns mode .samples = .changed 10 ∧
    assess turns mode .allChanges = .changed 10 ∧
    assess unknownMid mode .allChanges = .unresolved ∧
    assess back mode .samples = .changed 10 := by
  refine ⟨rfl,rfl,rfl,(continuous ..).mp rfl,rfl,rfl,rfl,rfl⟩

theorem during :
    site endsOnly mode (day 7) .samples = none ∧
    site endsOnly mode (day 7) .allChanges = some 10 ∧
    site turns mode (day 7) .samples = none ∧
    site turns mode (day 7) .allChanges = some 20 ∧
    site turns mode ⟨9,0⟩ .allChanges = some 20 ∧
    site turns mode ⟨9,1⟩ .allChanges = some 10 ∧
    site turns mode ⟨3,0⟩ .allChanges = none ∧
    site turns mode ⟨12,2⟩ .allChanges = none := by
  repeat' first | apply And.intro | rfl

theorem insufficient :
    ¬ ∃ read : Option Nat → Option Nat → Bool, ∀ s : Span,
      read (site s mode (day 3) .samples) (site s mode (day 12) .samples) = true ↔
        Throughout s mode 10 := by
  rintro ⟨p,h⟩
  have eq : p (some 10) (some 10) = true :=
    (h endsOnly).mpr ((continuous ..).mp rfl)
  have bad := (continuous ..).mpr ((h turns).mp eq)
  have ch : examine turns mode = .changed 10 := rfl
  rw [ch] at bad
  contradiction

end Dogma.Venue.History.Continuous.Tests
