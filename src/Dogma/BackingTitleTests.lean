import Dogma.BackingTitle
set_option autoImplicit false
namespace Dogma.Backing.Assent.Thing.Tests
open Forms (advance deposit)
def give : Clause := ⟨{offer with giver:=10},6⟩
def wordsFor (c : Clause) : List Vote :=
  [⟨1,17,⟨1,0⟩,(20,c)⟩,⟨2,17,⟨1,1⟩,(c.proposal.giver,c)⟩]
def hand := {deposit 17 10 with time:=⟨1,2⟩}
def go (vs : List Vote) (v := hand) (b := advance) (c := give)
    (s := Status.breached) (e := Evidence.yes) := interpret c b vs v ⟨2,0⟩ e s
def wrong : Clause := ⟨offer,6⟩
theorem title :
    go (wordsFor give)=.retained ∧ go (wordsFor give) hand advance give .proper=.restore ∧
    go (wordsFor give) hand advance give .pending=.inHands ∧
    go (wordsFor give) hand advance give .breached .unknown=.outsider ∧
    go (wordsFor wrong)=.outsider ∧ go (wordsFor wrong) hand advance wrong=.outsider ∧
    go (wordsFor {give with asset:=7})=.outsider ∧
    go (wordsFor {give with proposal:={give.proposal with terms:=72}})=.outsider ∧
    go (wordsFor give) {hand with time:=⟨1,1⟩}=.outsider ∧
    go (wordsFor give) {hand with uid:=2}=.outsider ∧
    go (wordsFor give) {hand with what:={hand.what with object:=.thing 7}}=.outsider ∧
    go (wordsFor give) hand {advance with source:=41}=.outsider ∧
    go [⟨2,17,⟨1,1⟩,(10,give)⟩]=.outsider ∧ go []=.outsider := by
  repeat' first | apply And.intro | rfl
end Dogma.Backing.Assent.Thing.Tests
