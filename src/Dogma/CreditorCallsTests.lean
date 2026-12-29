import Dogma.CreditorCallsProof
import Dogma.CreditorNamedTests
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 22000
namespace Dogma.Rank.Order.Pool.Terms.Named.Calls.Tests
open Named.Tests (a b c split signed spec base one)


def only (x y : Bond) : Clause Bond := .both (.atom x) (.deny (.atom y))
def first : Pact := ⟨one,[only a b]⟩
def next : Pact := ⟨one,[only b a]⟩
def ok (p : Pact) : Marks := [(20,p),(30,p)]
def run (p : Pact) := examine p (ok p)

theorem prior :
    inspect one (Named.Tests.signed one) = some [split 1 2] ∧
    run first = some [⟨split 1 2,[a]⟩] ∧ run next = some [⟨split 1 2,[b]⟩] ∧
    examine first (ok next) = none ∧ examine next [(20,next),(30,first)] = none := by
  repeat' first | apply And.intro | rfl



def y := {b with creditor:=30}
def z := {c with creditor:=20}
def ledger : Behaviour := ⟨[(a,1),(y,2),(z,1)],[20]⟩
def text : Text := ⟨{base with claims:=[a,y,z],conditions:=[
  .both (.atom (.calls 20)) (.deny (.atom (.calls 30))),.atom (.band 20 2 2)]},[spec a 1]⟩
def ask (x u : Bond) : Pact := ⟨text,[only x u]⟩
def either : Pact := ⟨text,[.either (only a z) (only z a)]⟩
def forbid : Pact := ⟨text,[.deny (.atom a),.deny (.atom z)]⟩
def wrong : Pact := ⟨text,[.deny (.atom c)]⟩

theorem separate :
    inspect text (Named.Tests.signed text) = some [ledger] ∧
    run (ask a z) = some [⟨ledger,[a]⟩] ∧
    run (ask z a) = some [⟨ledger,[z]⟩] ∧
    run either = some [⟨ledger,[z]⟩,⟨ledger,[a]⟩] := by
  repeat' first | apply And.intro | rfl

theorem noReuse :
    examine (ask a z) (ok (ask z a)) = none ∧
    examine (ask z a) [(20,ask a z),(30,ask z a)] = none ∧
    run forbid = some [] ∧ run wrong = none ∧
    run ⟨text,[.atom {a with key:=79}]⟩ = none ∧
    run ⟨text,[.atom y]⟩ = some [] := by
  repeat' first | apply And.intro | rfl

theorem conflict : ¬Compatible (Solution text) presented forbid.calls :=
  ((impossible forbid (ok forbid)).mp (by rfl)).2

end Dogma.Rank.Order.Pool.Terms.Named.Calls.Tests
