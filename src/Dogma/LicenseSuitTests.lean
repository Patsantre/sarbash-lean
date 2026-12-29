import Dogma.LicenseSuit
import Dogma.RevivalRefusalTests
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 15000
namespace Dogma.Edict.Passage.License.Tests
open Export
open Redress.Nature
def service := {goods with object:=.service 6, units:=1}
def revoke := {order with target:=service, scope:=⟨0,1⟩}
def work := {route with action:={route.action with object:=.service 6}}
def another := {work with area:=7}
def schedule : Schedule := ⟨[revoke],[work],true,true,[complaint]⟩
def blockedBoth := {schedule with paths:=[work,another], acts:=[revoke,{revoke with id:=42,territory:=7}]}
def broad : Policy := ⟨.openRule,.general⟩
def ask : Suit := ⟨service,day 9,service.answer,none,none,[],true,true,false⟩
def caseFile : Judgment :=
  ⟨ask,33,day 10,true,some ⟨33,7,4,day 9⟩,.creditor 4,true,true,true,2,1,10,false,5⟩
def see (s : Schedule) (j := caseFile) (full := true) (xs : List Trip := []) :=
  review broad .exceeds j s xs full
def out := {schedule with paths:=[work,another]}
def prior : Trip := ⟨⟨3,17,day 9,⟨7,3,4,.service 6,⟨0,1⟩⟩⟩,work⟩

theorem separate :
    ordered broad caseFile=true ∧ Redress.Nature.authorized broad .exceeds caseFile=true ∧
    see schedule=some ⟨.retained,false,false,false⟩ ∧
    see {schedule with wrongs:=[]}=some ⟨.closed,false,false,false⟩ ∧
    see {schedule with wrongs:=[]} caseFile false=some ⟨.causeOpen,false,false,false⟩ ∧
    see blockedBoth=some ⟨.causeOpen,false,false,false⟩ ∧
    see {blockedBoth with wrongs:=[complaint,{complaint with concerns:=42}]}=
      some ⟨.retained,false,false,false⟩ ∧
    see {schedule with allPaths:=false}=none ∧ see {schedule with allActs:=false}=none ∧
    see {schedule with paths:=[]}=some ⟨.physicalGap,false,false,false⟩ ∧
    see schedule caseFile true [prior]=none := by
  repeat' first | apply And.intro | rfl

theorem stillPossible :
    see out=some ⟨.canShip,true,true,true⟩ ∧ caseFile.granted=false ∧
    see out {caseFile with suit:={ask with possible:=false}}=some ⟨.canShip,true,true,true⟩ ∧
    see out {caseFile with orderInKind:=false}=some ⟨.canShip,true,false,false⟩ ∧
    see out {caseFile with motion:=none}=some ⟨.canShip,true,true,false⟩ ∧
    see out {caseFile with suit:={ask with limits:=[.nature]}}=some ⟨.canShip,false,false,false⟩ ∧
    see out {caseFile with suit:={ask with asked:={ask.asked with byWhom:=9}}}=
      some ⟨.canShip,false,false,false⟩ ∧
    see {out with paths:=[work,{another with action:={another.action with deal:=18}}]}=
      some ⟨.retained,false,false,false⟩ ∧
    see {out with paths:=[work,{another with promised:=false}]}=
      some ⟨.retained,false,false,false⟩ := by
  repeat' first | apply And.intro | rfl

def inquiry :=
  let f := Treasury.Refusal.Tests.atBan.delay
  {f with breach:={f.breach with debt:=service}}
def license (responsible : Bool) : Risk.Case :=
  ⟨revoke,[work],[{complaint with causedIssuance:=responsible}],calendar service (day 9) [],
    0,inquiry,day 20,false⟩
theorem risk (v : Risk.Reading) (u : Redress.Delay.Onset) :
    Risk.affected (license true)=true ∧ Risk.barrier (license true)=.retained ∧
    Risk.result v u (license true)=true ∧ Risk.cost v u (license true) false 9=9 ∧
    Risk.barrier (license false)=.ceased ∧ Risk.result v u (license false)=false ∧
    Risk.cost v u (license false) false 9=0 := by
  cases v <;> cases u <;> repeat' first | apply And.intro | rfl
end Dogma.Edict.Passage.License.Tests
