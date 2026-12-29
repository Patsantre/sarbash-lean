import Dogma.OpenLetterProof
import Dogma.WaitCommonTests
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
namespace Dogma.Cession.Mail.WithoutLetter.Common.Original.Examples
open Tests
def exampleCase (n : Nat) := {series (.thing 8) n [fresh,former] with inventory:=.unknown}
def denied := key (.decided false (some .excluded))
def two (n : Nat) :=
  let q := exampleCase 19
  {q with moves := q.moves ++ [Item.mk 105 61 cut (Action.pay ⟨41,11,21,.thing 8,n⟩)]}
def only (msg : Letter) := {series (.thing 8) 19 [msg] with inventory:=.unknown}

theorem earlier :
    balances (exampleCase 19) = [some (54,0,19,0),some (73,0,0,19)] ∧
    Common.read (exampleCase 19) = none ∧
    answer (exampleCase 19) = denied ∧
    read (exampleCase 19) = denied ∧
    read {exampleCase 19 with inventory:=.no} = denied ∧
    read {exampleCase 19 with inventory:=.yes} = denied ∧
    read {exampleCase 19 with inventory:=.conflict} = none ∧
    read (exampleCase 72) = denied ∧
    read (exampleCase 73) = none ∧
    read (two 53) = denied ∧
    read (two 54) = none ∧
    read goods = pending ∧ read allGoods = none := by
  repeat' first | apply And.intro | rfl

theorem scope :
    read (only former) = denied ∧
    read (only fresh) = none ∧
    read (only {former with addressed:=12}) = none ∧
    read (only {former with sent:=cut}) = none ∧
    read (only {former with reached:=some later}) = none ∧
    read (only {former with reached:=none}) = none ∧
    read (only {former with written:=false}) = none ∧
    read (only {former with reached:=some cut}) = denied ∧
    read (only {former with about:={m with id:=102}}) = none ∧
    read (withProof note) = cleared := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Mail.WithoutLetter.Common.Original.Examples
