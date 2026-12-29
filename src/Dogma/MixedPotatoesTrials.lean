import Dogma.MixedPotatoes
set_option autoImplicit false
namespace Dogma.Defects.Volunteer.Store.Trials
open Actor Stock

def batch (n : Nat) : Case :=
  {supply with separateLapse:=false,frame:={supply.frame with
    principal:={supply.frame.principal with units:=n},
    proposal:={supply.frame.proposal with what:={supply.frame.proposal.what with units:=n}}}}
def mixed (n : Nat) : Count :=
  ⟨{lot with units:=6},(batch n).frame.proposal,history,true,0,6+n,0,.yes⟩
def test (x : Count) (c := batch 4) (full := true) :=
  decideLoss .context c full (explain c .assumesOrder) x
def old (n : Nat) := lossAt .context (batch n) true
  (explain (batch n) .assumesOrder) {lot with units:=6} history {harm with lost:=6}
def x := mixed 4
theorem sameStock :
    old 4 = some 30 ∧ old 5 = some 30 ∧ x.lost = 10 ∧
    test x = some ⟨30,6,4⟩ ∧ test (mixed 5) (batch 5) = some ⟨30,6,5⟩ ∧
    test x (batch 5) = none ∧ test (mixed 5) = none ∧
    test {x with lost:=6} = none ∧ test {x with lost:=6,saved:=4} = none ∧
    test {x with removed:=1,lost:=9} = none ∧
    test {x with removed:=1,lost:=10} = none := by
  repeat' first | apply And.intro | rfl

theorem distinctions :
    test {x with act:={history with delivery:=99}} = none ∧
    test {x with link:=.unknown} = none ∧ test {x with complete:=false} = none ∧
    test {x with stock:={x.stock with owner:=30}} = none ∧
    test {x with stock:={x.stock with article:=7}} = none ∧
    test x (batch 4) false = none ∧
    test x {batch 4 with frame:={(batch 4).frame with directions:=[instruction false true]}} = none ∧
    test x {batch 4 with asOf:=⟨7,0⟩} = none ∧
    test x {batch 4 with asOf:=⟨7,1⟩} = some ⟨30,6,4⟩ ∧
    test {x with act:={history with mixed:=⟨6,0⟩}} = none := by
  repeat' first | apply And.intro | rfl

theorem split (a b) : Portion x a b ↔ a = 6 ∧ b = 4 := by
  exact ⟨((partition x).mp rfl).2 a b, by rintro ⟨rfl,rfl⟩; unfold Portion; decide⟩

theorem otherDelay :
    let y := {batch 4 with separateLapse:=true}
    test x y = some ⟨30,6,4⟩ ∧
    evaluate .context y true (explain y .assumesOrder) = some (some 30,some 10) ∧
    decideLoss .context y true (explain y .wantsClaim) x = none := by
  exact ⟨rfl,rfl,rfl⟩
end Dogma.Defects.Volunteer.Store.Trials
