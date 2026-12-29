import Dogma.PersonalDeath
set_option autoImplicit false
set_option maxHeartbeats 6800000
namespace Dogma.Personal.Promise.Death.Probes
open Natural Natural.Check Window
def deceased : Notice := ⟨⟨55,0,⟨4,0⟩⟩,⟨.yes,.yes,.no⟩,⟨5,0⟩⟩
def novel := {workFile with debt:={workFile.debt with units:=10}}
def accepted (q : Nat) := {give with what:={give.what with units:=q}}
def loss : Award := ⟨7,81,⟨3,3⟩,⟨6,0⟩,1,7⟩
def cut : Moment := ⟨6,1⟩
def event (p : Evidence) := {deceased with proof:={deceased.proof with personal:=p}}
def proof (p : Evidence) := (state novel (event p) cut,stop tested novel (event p) [accepted 3] cut)

theorem fate :
    proof .yes = (.established .ended,some ⟨7,100,⟨4,0⟩,7⟩) ∧
    proof .no = (.established .estate,none) ∧
    proof .unknown = (.missing,none) ∧ proof .conflict = (.impossible,none) ∧
    state novel deceased ⟨3,9⟩ = .established .original ∧
    state novel deceased ⟨4,1⟩ = .missing ∧
    stop tested novel deceased [accepted 10] cut = none ∧
    stop tested novel deceased [{accepted 3 with time:=⟨4,0⟩}] cut = none ∧
    stop tested novel deceased [{accepted 3 with time:=⟨4,1⟩}] cut = none ∧
    stop tested novel {deceased with event:={deceased.event with who:=1}} [accepted 3] cut = none ∧
    stop {tested with signed:=⟨4,0⟩} novel deceased [] cut = none := by
  repeat' first | apply And.intro | rfl

def oldLoss (a : Award) := previous tested workFile deceased [] cut a
theorem earlierLoss :
    stop tested workFile deceased [] cut = some ⟨7,100,⟨4,0⟩,1⟩ ∧
    oldLoss loss = some (bill 7) ∧
    stop tested workFile deceased [give] cut = none ∧
    previous tested workFile deceased [give] cut loss = some (bill 7) ∧
    oldLoss {loss with arose:=⟨4,0⟩} = none ∧ oldLoss {loss with arose:=⟨3,1⟩} = none ∧
    oldLoss {loss with known:=⟨7,1⟩} = none ∧ oldLoss {loss with principal:=17} = none ∧
    oldLoss {loss with loss:=7} = none ∧ oldLoss {loss with unpaid:=0} = some (.known none) ∧
    previous tested {workFile with defaultAt:=none} deceased [] cut loss = none := by
  repeat' first | apply And.intro | rfl
def excluded := {tested with guaranty:={tested.guaranty with covers:=fun _ => false}}
def cap (spent : Nat) := {tested with
  guaranty:={tested.guaranty with totalPaymentLimit:=some 2},spent}
def limited (c : Cover) := (stop c novel deceased [accepted 3] cut,
  room c, previous c novel deceased [accepted 3] cut loss)

theorem workAndMoney :
    principalOnly novel deceased [accepted 3] cut=some 7 ∧
    principalOnly novel deceased [accepted 10] cut=none ∧
    limited excluded=(none,none,some (.known none)) ∧
    limited (cap 2)=(none,some 0,some (.known none)) ∧
    limited (cap 1)=(some ⟨7,100,⟨4,0⟩,7⟩,some 1,some (bill 1)) ∧
    limited (cap 0)=(some ⟨7,100,⟨4,0⟩,7⟩,some 2,some (bill 2)) ∧
    limited tested=(some ⟨7,100,⟨4,0⟩,7⟩,none,some (bill 7)) ∧
    stop {tested with guaranty:={tested.guaranty with covers:=fun k=>k == .principal}}
      novel deceased [accepted 3] cut=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Promise.Death.Probes
