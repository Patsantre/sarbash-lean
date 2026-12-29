import Dogma.RiskSite
import Dogma.RiskPartialTests
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 18000000
namespace Dogma.Indemnify.Title.Site.Tests
open Indemnify.Trials (day window)
open Title.Trials (x act fund pay)
def main : Bond := ⟨20,30,9,.agreement,1,5,.doAct,.work 90,1⟩
def sub : Bond := ⟨4,31,20,.agreement,2,1,.doAct,.work 90,1⟩
def site : Contract :=
  ⟨main,sub,90,8,90,2,day 5,3,⟨7,2⟩,x.original,act⟩
def trace (k : Contract) (e := fund 10 1 100) (f := x) (ys := ([] : List (Item Delivery))) :=
  (shift f k .proportional window ys e).map fun s =>
    (s.acquired.b.debtor,s.acquired.b.creditor,s.acquired.b.units,s.prior.b.units)
theorem result :
    trace site=some (3,1,100,0) ∧
    trace site (fund 10 1 40)=some (3,1,40,60) ∧
    trace site (fund 7 1 100)=none ∧ trace site (fund 7 2 100)=some (3,1,100,0) ∧
    trace site (fund 10 1 80) x [fund 7 1 20]=none ∧
    trace site (fund 10 1 80) x [pay 8 1 2 20]=some (3,1,80,0) ∧
    trace site (fund 10 1 80) Partial.Tests.partialFile=some (3,1,60,40) ∧
    trace site (pay 10 1 2 100)=none ∧ trace site (fund 10 1 0)=none := by
  repeat' first | apply And.intro | rfl

theorem details :
    trace {site with main:={main with debtor:=4}}=none ∧
    trace {site with sub:={sub with source:=8}}=none ∧
    trace {site with equipment:=9}=none ∧ trace {site with owner:=4}=none ∧
    trace {site with areaAtLoss:=3}=none ∧ trace {site with wrongdoer:=1}=none ∧
    trace {site with born:=day 9}=none ∧
    trace {site with right:={x.original with b:={x.original.b with creditor:=7}}}=none ∧
    trace {site with record:={act with unlawful:=.unknown}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Title.Site.Tests
