import Dogma.ChattelElection
import Dogma.ChattelOfficeTests
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Redress.Chattel.Office.Close.Tests
open Chattel.Trials (a)
open Office.Tests (w u out got grantRecord inEvent)
open Roll.Tests (contract cash item)
def transfer (h : Harm) (ys : List (Item Delivery)) (e := got) (t := u 4) :=
  resolve {contract h with tape:=ys} (Replacement.Action.Tests.contract a false)
    none w out e t
def later := {cash 3 with time:=u 4,uid:=60}

theorem balanceAfter :
    transfer .independent []=some (some ⟨0,7,0⟩,some ⟨0,7,0⟩) ∧
    transfer .independent [cash 2]=some (some ⟨2,5,0⟩,some ⟨2,5,0⟩) ∧
    transfer .independent [cash 2,later]=some (some ⟨2,5,0⟩,some ⟨5,2,0⟩) ∧
    transfer .independent [cash 2,later] got (u 3)=some (some ⟨2,5,0⟩,some ⟨2,5,0⟩) ∧
    transfer .independent [cash 5,later]=some (some ⟨5,2,0⟩,some ⟨7,0,1⟩) ∧
    transfer .value []=some (none,none) ∧
    transfer .value [cash 2]=none ∧
    transfer .value [later]=none ∧
    transfer .independent [cash 2,item]=none := by
  repeat' first | apply And.intro | rfl

theorem evidence :
    transfer .independent [] got (u 2)=none ∧
    transfer .independent [] out=none ∧
    transfer .independent [] (inEvent {grantRecord with into:=7})=none ∧
    transfer .independent [] {got with deal:=5}=none ∧
    transfer .independent [{cash 2 with uid:=32}]=none ∧
    transfer .independent [{cash 2 with uid:=34}]=none ∧
    transfer .independent [{cash 2 with time:=u 3}]=none ∧
    transfer .independent [{cash 2 with deal:=5}]=none ∧
    transfer .independent [{cash 2 with what:={(cash 2).what with recipient:=7}}]=none ∧
    transfer .independent [{cash 2 with time:=u 1}]=some (some ⟨0,7,0⟩,some ⟨2,5,0⟩) := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Chattel.Office.Close.Tests
