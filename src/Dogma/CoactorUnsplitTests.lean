import Dogma.CoactorUnsplitAmount
import Dogma.TeamPriorityTests



set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 6300000

namespace Dogma.Personal.Team.Book.Account.Priority.Notice.Unsplit.Trials
open Priority.Tests (ask signedBy)
def t (p : Nat) : Moment := ⟨4,p⟩
def pact : Agreement := ⟨⟨⟨loan 7 1,[4,3],76⟩,[],false,.silent⟩,[4],3,.all⟩
def one := ask 4 1 pact
def two := ask 3 6 pact
def order (xs : List Letter) : File :=
  ⟨pact,[1,3,4].map (signedBy pact),t 0,xs,[],.regular,.notRequested,0⟩
def paid (giver : Person) (position : Nat) (received := true) (n := 1) :=
  {order [one,two] with bank:=[Whole.wire ⟨101,11,t position,⟨7,giver,1,.money 1,n⟩⟩ received]}

theorem unit :
    plan (order []) (t 6)=none ∧ observed (order [one,two]) two=none ∧
    planFor (order []) (t 6)=some ⟨1,11,t 0,t 6,[4],.all,[[4]],3⟩ ∧
    planFor (order [one]) (t 6)=some ⟨1,11,t 0,t 6,[4],.all,[],3⟩ ∧
    seen (order [two]) two=some false ∧ amount (order [two]) two=some 0 ∧
    seen (order [one,two]) two=some true ∧ amount (order [one,two]) two=some 1 := by
  repeat' first | apply And.intro | rfl

theorem payment :
    seen (paid 4 5) two=some true ∧ amount (paid 4 5) two=some 0 ∧
    amount (paid 4 5 false) two=some 1 ∧ amount (paid 4 7) two=some 1 ∧
    amount (paid 4 6) two=none ∧ amount (paid 4 1) two=none ∧
    seen (paid 9 5) two=some true ∧ amount (paid 9 5) two=none ∧
    amount (paid 4 5 true 2) two=none := by
  repeat' first | apply And.intro | rfl

theorem evidence :
    planFor {order [] with signs:=[signedBy pact 1,signedBy pact 3]} (t 6)=none ∧
    seen (order [one,two,two]) two=none ∧
    seen (order [ask 4 1 pact 1 false,two]) two=some false ∧
    seen (order [ask 4 1 pact 9,two]) two=some false ∧
    seen (order [one]) two=none ∧ seen (order [two,ask 4 7 pact]) two=some false ∧
    seen (order [{one with time:=t 6},two]) two=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Team.Book.Account.Priority.Notice.Unsplit.Trials
