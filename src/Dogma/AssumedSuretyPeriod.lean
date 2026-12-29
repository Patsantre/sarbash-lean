import Dogma.AssumedSuretyBounds
import Dogma.AssumedSuretyFundsTests
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 15000000
namespace Dogma.Assumption.Protection.Backup.Funding

theorem everyDay (c a) (ok : assess c=some a) :
    ∀ i,c.file.security.validFrom.day≤i → i≤c.file.atTime.day → c.text.contract.activeOn i=true := by
  obtain ⟨b,rs,⟨h,_,_⟩,_⟩ := (audit ..).mp ok
  exact h.2.2.2.2.2.2.1.2

namespace Cases
def omit (i : Nat) :=
  basic {standard with contract:={promise with activeOn:=fun n => n != i}}
def skip (i : Nat) := assess (rows [pay 20] (omit i))

theorem continuity :
    assess (omit 2)=none ∧ skip 2=none ∧ skip 0=none ∧ skip 6=none ∧
    skip 7=none ∧ skip 9=none ∧ skip 10=Backup.Tests.both 50 ∧
    assess basic=Backup.Tests.both 70 := by
  repeat' first | apply And.intro | rfl

def history (seen : Moment) :=
  let c := rows [pay 17 18 6]
  let b := c.file.record
  let f := {b.facts with messages:=b.facts.messages.map (fun m => {m with provedOn:=⟨8,0⟩})}
  {c with file:={c.file with record:={b with facts:=f},atTime:=⟨6,1⟩,seen}}

theorem retrospective :
    assess (history ⟨6,1⟩)=none ∧ assess (history ⟨7,9⟩)=none ∧
    assess (history ⟨8,0⟩)=Backup.Tests.both 53 ∧
    assess (history ⟨10,0⟩)=Backup.Tests.both 53 := by
  repeat' first | apply And.intro | rfl
end Cases
end Dogma.Assumption.Protection.Backup.Funding
