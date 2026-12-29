import Dogma.UnderlyingSiteLaw
import Dogma.UnderlyingGroundTests
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace Dogma.Backing.UnderlyingGround.OnSite.Tests
open UnderlyingGround.Tests

def present (place : Nat) (received := true) : Record :=
  ⟨law,4,[⟨.term,7⟩],.alternative,{site place with received:=received}⟩
def filled := {law with file:={law.file with events:=[(site 7).act]}}
def foreign := {present 7 with offer:={site 7 with act:=item 9 4}}
def earlyFile := {present 7 with matter:=early}
def charged (r : Record) := (run r bad).map fun xs =>
  xs.map fun x => (x.1.request .present,x.2)


theorem sameAct :
    (present 7).offer.act = (present 8).offer.act ∧
    effect (present 7) = .performed ∧ effect (present 8) = .review ∧
    effect (present 8 false) = .offered ∧
    charged (present 7) = some [(none,some false)] ∧
    charged (present 8) = none ∧
    charged (present 8 false) = some [(some underLaw,some false)] ∧
    charged (present 7 false) = some [(some underLaw,some false)] := by
  repeat' first | apply And.intro | rfl

theorem evidence :
    effect foreign = .outside ∧ effect earlyFile = .outside ∧
    effect {present 7 with matter:=filled} = .outside ∧
    effect {present 7 with rules:=[]} = .review ∧
    effect {present 7 with rules:=[⟨.law,7⟩,⟨.term,8⟩]} = .review ∧
    effect {present 7 with rules:=[⟨.law,7⟩,⟨.term,7⟩]} = .performed ∧
    run foreign bad = none ∧ run earlyFile good = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Backing.UnderlyingGround.OnSite.Tests
