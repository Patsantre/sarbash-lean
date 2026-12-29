import Dogma.OffsetReasonsTogether
import Dogma.OffsetFutureTests
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000
namespace Dogma.Offset.Register.Audit.Dates.Roles.Outlook.Mixed
open Dates.Examples Register.Tests
open Veto (Kind)
def extra (a b : List Kind) : More :=
  fun i => if i=10 then a else if i=20 then b else []
def inspect (s : Source) (a b : List Kind) (v := Veto.Social.recipient)
    (w := kind .other) :=
  let f := Example.ask 5
  let r := folders f
  let x := inspectAll s (extra a b) (evidence f) .filed (index r) {} v w [q] ⟨3,1⟩
  x.toOption.map fun rs => rs.map fun y => y.2.map fun z =>
    (left r z.1.ledger 10,left r z.1.ledger 20,z.1.ledger.money 20,z.1.ledger.offset 20,z.1.failure.isSome)

def summary (a b cash n : Nat) : Option (List (Option (Option Nat × Option Nat × Nat × Nat × Bool))) :=
  some [some (some a,some b,cash,n,false)]
def stopped := summary 5 8 0 0
def posted := summary 0 3 0 5

theorem roles (k : Kind) (social : k≠.other) :
    inspect .quotation [] [k]=stopped ∧
    inspect .quotation [k] [] .either=stopped ∧
    inspect .quotation [k] [] .recipient=posted ∧
    inspect .quotation [k] [k] .recipient=stopped := by
  cases k <;> first | contradiction | repeat' first | apply And.intro | rfl

theorem overlaps :
    inspect .shortList [] [.life]=posted ∧
    inspect .shortList [] [.life,.health]=stopped ∧
    inspect .shortList [] [.alimony,.life]=stopped ∧
    inspect .shortList [] [.other,.support]=stopped ∧
    inspect .shortList [.health] [.life]=posted ∧
    inspect .shortList [.health] [.life] .either=stopped ∧
    inspect .shortList [] [.life] .recipient (kind .health)=stopped ∧
    inspect .withoutSocial [] [.life,.health]=posted ∧
    inspect .withoutSocial [] [.life,.health] .either {kind .other with statute:=.yes}=stopped ∧
    causes .quotation (kind .life) (extra [] [.health,.alimony]) 20=[.life,.health,.alimony] ∧
    causes .shortList (kind .life) (extra [] [.health,.alimony]) 20=[.health,.alimony] := by
  repeat' first | apply And.intro | rfl
end Dogma.Offset.Register.Audit.Dates.Roles.Outlook.Mixed
