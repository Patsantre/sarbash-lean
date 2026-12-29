import Dogma.MixedInstallation
import Dogma.MixedPatrolTests
set_option autoImplicit false
set_option maxHeartbeats 12500000
namespace Dogma.Redress.Shared.Division.Lamps.Staff.Tests
open Fault.Trials (day)
open Lamps.Tests (premises lamp receipt late duty allocation)
def work (t : Moment) : Actors.Action :=
  let y := lamp t
  ⟨11,⟨35,20,2,0,true,day 2,none⟩,{y with what:={y.what with giver:=35}},.yes,.yes,.no⟩
def early := work (day 4)
def act (a : Actors.Action) := Entry.worker a (day 6)
def assess (es : List Entry) (n : Nat) (full := Evidence.yes) :=
  (claim premises es full (some ⟨1,4⟩) n (day 8) [Lamps.Tests.receipt]).map (fun z => z.2.2)
def byDay (t : Moment) (n : Nat) := assess [act (work t)] n

theorem byStaff :
    Actors.imputed Lamps.Tests.duty early=.yes ∧ marked Lamps.Tests.duty early=lamp (day 4) ∧
    allocation {premises with installed:=[early.happened]} 2 (some ⟨1,4⟩) [Lamps.Tests.receipt]=[] ∧
    assess [.direct early.happened] 2=[] ∧
    byDay (day 4) 0=[⟨0,4,0⟩] ∧ byDay (day 4) 2=[] ∧
    byDay (day 4) 0=assess [.direct (lamp (day 4))] 0 ∧
    byDay (day 5) 0=[⟨0,4,0⟩] ∧ byDay ⟨5,1⟩ 2=[⟨2,2,0⟩] ∧
    assess [] 2=[⟨2,2,0⟩] ∧ assess [] 2 .unknown=[] ∧
    assess [.direct {early.happened with deal:=6}] 2=[⟨2,2,0⟩] ∧
    assess [.direct {early.happened with what:={early.happened.what with forKey:=22}}] 2=
      [⟨2,2,0⟩] := by
  repeat' first | apply And.intro | rfl

theorem evidence :
    assess [act {early with status:=.unknown}] 2=[] ∧
    assess [act {early with atWork:=.conflict}] 0=[] ∧
    assess [act {early with office:={early.office with employer:=10}}] 2=[] ∧
    assess [act {early with office:={early.office with untilTime:=some (day 4)}}] 0=[] ∧
    assess [act {early with office:={early.office with debt:=1}}] 0=[] ∧
    assess [.worker early (day 8)] 2=[] ∧ assess [.worker early (day 3)] 0=[] ∧
    assess [act early,act early] 0=[] ∧ assess [act early,.direct (lamp (day 4))] 0=[] ∧
    assess [act {early with happened:={early.happened with uid:=41}}] 0=[] ∧
    assess [act {early with happened:={early.happened with uid:=47}}] 0=[] ∧
    assess [act {early with caused:=.yes}] 0=[⟨0,4,0⟩] := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Shared.Division.Lamps.Staff.Tests
