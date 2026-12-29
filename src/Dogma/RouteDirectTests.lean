import Dogma.RouteDirectLaw
import Dogma.RoutingLossTests
set_option autoImplicit false
namespace Dogma.RoutingLoss.DirectPlus
open Recipient Redress
open Redress.WrongPay (Story)
open Verification Verification.Request

namespace Examples
open RoutingLoss.Tests (story view pass part deadline review nine)
set_option maxHeartbeats 2200000

def cash (n : Nat) (t := deadline) : Pay := ⟨80,3,t,⟨7,10,20,.money 1,n⟩⟩
def issued : Pay := {paid 99 with what:={(paid 99).what with units:=61}}
def split (p : Pay) : Story := {story [p] with payment:=issued}
def extra (t : Moment) (n := 61) := story [pass,part,cash n t]
def sources (x : Pay) : Origin := fun p => if p.uid==80 then some p else some x
def current (s : Story) (t := review) :=
  (DirectPlus.evaluate (sources s.payment) .author {} s [] t).map fun z =>
    (z.1.account,z.1.claim,z.2)
def sent := split (cash 39)

theorem twoIssues :
    view sent review (sources issued)=some (100,some 100,some 9) ∧
    current sent=some (⟨39,61,0⟩,some RoutingLoss.Tests.demand,some nine) ∧
    current (split (cash 38))=some (⟨38,62,0⟩,some {RoutingLoss.Tests.demand with quantity:=62},some nine) ∧
    current (extra deadline)=some (⟨100,0,0⟩,none,none) ∧
    current (extra deadline 67)=some (⟨100,0,6⟩,none,none) := by
  repeat' first | apply And.intro | rfl

theorem cut :
    current (extra ⟨5,1⟩) deadline=some (⟨39,61,0⟩,some RoutingLoss.Tests.demand,none) ∧
    current (extra ⟨5,1⟩) ⟨5,1⟩=some (⟨100,0,0⟩,none,none) ∧
    current (extra ⟨5,1⟩)=some (⟨100,0,0⟩,none,some nine) ∧
    current (extra ⟨5,1⟩ 60)=some (⟨99,1,0⟩,some {RoutingLoss.Tests.demand with quantity:=1},some nine) ∧
    DirectPlus.evaluate (sources (paid 99)) .author {} (story [pass,part]) [] review=
      some RoutingLoss.Tests.expected := by
  repeat' first | apply And.intro | rfl

def change (p : Pay) := current (split p)
def untouched := some (Account.mk 0 100 0,some {RoutingLoss.Tests.demand with quantity:=100},some nine)

theorem identity :
    change {cash 39 with what:={(cash 39).what with giver:=11}}=untouched ∧
    change {cash 39 with what:={(cash 39).what with recipient:=21}}=untouched ∧
    change {cash 39 with what:={(cash 39).what with forKey:=8}}=untouched ∧
    change {cash 39 with deal:=4}=untouched ∧
    change {cash 39 with uid:=71}=none ∧
    DirectPlus.evaluate (fun _ => none) .author {} sent [] review=none ∧
    DirectPlus.evaluate (fun _ => some issued) .author {} sent [] review=none ∧
    DirectPlus.evaluate (fun _ => none) .author {} (story [pass,part]) [] review=none ∧
    current {sent with later:=[cash 39,cash 39 ⟨5,1⟩]}=none := by
  repeat' first | apply And.intro | rfl

end Examples
end Dogma.RoutingLoss.DirectPlus
