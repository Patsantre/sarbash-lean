import Dogma.RiskSiteBook
import Dogma.RiskSiteTests
set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 19000000
namespace Dogma.Indemnify.Title.Site.Book.Tests
open Site.Tests (site main sub)
open Partial.Tests (partialFile first second extra)
open Indemnify.Trials (window)
open Title.Trials (act fund)
def record : Record := ⟨main,sub,.yes⟩
def fx := {extra with what:={extra.what with object:=.money 2}}
def thing := {fund 10 4 10 with what:={extra.what with object:=.thing 7}}
def report (es) := statement partialFile act .proportional window es
def granted (k : Contract) (es : List (Item Delivery)) (e := first) (r := record) :=
  (transfer r partialFile k .proportional window es e).map fun z =>
    (z.acquired.b.units,z.prior.b.units)
theorem cashOnly :
    report [first,second,extra]=some (60,⟨40,60,0,0,60,10⟩,[]) ∧
    report [first,second,fx,thing]=some (60,⟨40,60,0,0,60,0⟩,[fx,thing]) ∧
    report [first,second,extra,thing]=some (60,⟨40,60,0,0,60,10⟩,[thing]) ∧
    report [first,second,fx,extra]=none ∧ report [first,fx,second]=none ∧
    granted site [first,second] fx=none ∧ granted site [first,second] thing=none := by
  repeat' first | apply And.intro | rfl
theorem acts :
    granted site []=some (40,60) ∧ granted site [first] second=some (20,40) ∧
    granted site [] (fund 7 1 40)=none ∧ granted site [] (fund 7 2 40)=some (40,60) ∧
    granted {site with main:={main with deal:=29}} []=none ∧
    granted {site with main:={main with source:=7}} []=none ∧
    granted {site with sub:={sub with source:=19}} []=none ∧
    granted site [] first {record with verified:=.unknown}=none ∧
    granted site [first,{fx with time:=⟨10,1⟩}] second=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Title.Site.Book.Tests
