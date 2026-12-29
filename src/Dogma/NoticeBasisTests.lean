import Dogma.NoticeBasis
set_option autoImplicit false
set_option maxHeartbeats 8900000
set_option maxRecDepth 19000
namespace Dogma.Personal.NewParty.Basis.Tests
open Assumption Assumption.Trials Exact
open Life.Surety
def news : Course := ⟨⟨100,91,4,7,1,8,5⟩,⟨1,0⟩,1,1⟩
def permit : Form := ⟨.express,.list [6],.list [6,7],⟨0,4⟩,4,100,two.ref⟩
def replyAt (d p : Nat) : Answer := ⟨⟨100,91,4,true,some [7],d⟩,p⟩
def agreement (transfer : Bool) :=
  if transfer then pact .three none true .release else pact .creditorAndIncoming
def file (swap : Bool) : File :=
  let a := agreement swap
  ⟨original,100,4,a,gathered a 1,news,⟨10,0⟩,⟨10,0⟩,permit,[]⟩
def changed := file true
def added := file false
def run (f : File) (a:=Membership.fixed) (r:=Policy.clearOnly)
    (v:=OldReading.byPerson) (k:=Clock.dispatch) := inspect a r v k f

theorem membership :
    run changed=some [(.gone,.gone)] ∧
    run changed .moving=some [(.gone,.stays)] ∧
    run {changed with approval:={permit with atSigning:=.indefinite}}=some [(.gone,.gone)] ∧
    run {changed with approval:={permit with atSigning:=.missing}}=some [(.gone,.gone),(.gone,.stays)] ∧
    run {changed with approval:={permit with statement:=.inLoan}} .moving=some [(.gone,.gone)] ∧
    run {changed with approval:={permit with statement:=.inLoan}} .moving .inferred=some [(.gone,.stays)] ∧
    run {changed with approval:={permit with ref:={two.ref with version:=5}}}=none ∧
    run {changed with guarantor:=9}=none ∧
    run {changed with course:={news with transfer:=⟨0,1⟩}}=none ∧
    run {changed with facts:=gathered two 1}=none ∧
    run {changed with debt:={original with key:=19}}=none := by
  repeat' first | apply And.intro | rfl

def respondAt (r : Answer) (k:=Clock.dispatch) :=
  run {changed with replies:=[r]} .fixed .clearOnly .byPerson k
def soon (p : Nat) :=
  run {changed with course:={news with notice:={news.notice with delivered:=1},receivedAt:=2}, replies:=[replyAt 1 p]}

theorem date :
    run added=some [(.stays,.gone)] ∧ run added .fixed .clearOnly .whole=some [(.gone,.gone)] ∧
    respondAt (replyAt 9 1)=some [(.gone,.gone)] ∧
    respondAt (replyAt 9 1) .receipt=some [(.gone,.stays)] ∧
    soon 2=some [(.gone,.gone)] ∧ soon 3=some [(.gone,.stays)] ∧
    run {changed with cut:=⟨6,1⟩}=some [(.gone,.waiting)] ∧
    run {added with cut:=⟨6,1⟩}=some [(.stays,.waiting)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.NewParty.Basis.Tests
