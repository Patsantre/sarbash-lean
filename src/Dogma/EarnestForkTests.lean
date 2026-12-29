import Dogma.EarnestFork
import Dogma.EarnestReturnTests
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 12000
namespace Dogma.Earnest.Bargain.Course.Trial
open Right.Example (buyer kept)
open Bargain.Trial (deadline d y p q late real)
open Restore.Trial (pair first last b)

def empty (x : Case) (w := buyer) : History := ⟨x,[],[],.yes,22,w⟩
def disputed := empty deadline
def closed := {disputed with ends:=[pair deadline]}
def paid := {closed with back:=[first,last]}
def net (h : History) (t := d) := restitution h t d .obligation .combined
def judge (h : History) (t := d) := retain h t d
def early := {buyer with established:=⟨6,1⟩}
def fixed := {deadline with log:=[p,q]}
theorem against :
    priceLeft y early.established d=some (90,true) ∧ unpaid y 22 early d=none ∧
    judge (empty y early)=some kept ∧ judge (empty fixed early)=none ∧
    judge (empty fixed)=some kept ∧ judge (empty late early)=none ∧
    judge (empty late real)=some kept ∧
    judge (empty y {early with established:=q.time})=none ∧
    judge (empty y {early with failed:=false})=none ∧
    judge (empty fixed {early with established:=deadline.offer.due})=none := by
  repeat' first | apply And.intro | rfl

theorem common :
    judge disputed=some kept ∧ net disputed=none ∧
    judge {disputed with complete:=.unknown}=none ∧
    judge {disputed with back:=[first]}=none ∧
    net closed=some (b,0,10) ∧ judge closed=none ∧
    net paid first.time=some (b,4,6) ∧ net paid=some (b,10,0) ∧
    judge paid=none ∧ judge {paid with back:=[first]}=none ∧
    net {paid with complete:=.conflict}=none ∧
    net {paid with ends:=[pair deadline,pair deadline]}=none ∧
    judge {paid with ends:=[pair deadline,pair deadline]}=none := by
  repeat' first | apply And.intro | rfl
def duplicate := {y with log:=[p,q,{p with time:=⟨7,1⟩}]}
def disputedGoods := empty duplicate early
theorem afterBreach :
    order duplicate early.established=true ∧ order duplicate d=false ∧
    Clock.review duplicate 22 early d d=some kept ∧
    judge disputedGoods ⟨7,0⟩=some kept ∧ judge disputedGoods ⟨7,1⟩=none ∧
    judge disputedGoods=none ∧ judge (empty y early)=some kept ∧
    net {closed with sale:={deadline with log:=[p,q,{p with time:=⟨7,1⟩}]}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Earnest.Bargain.Course.Trial
