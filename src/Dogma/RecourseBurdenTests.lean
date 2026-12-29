import Dogma.RecourseBurden
import Dogma.GoodsMagnitudeTests
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 17000000
namespace Dogma.Plural.RecourseGoods.Burden.Examples
open RecourseGoods.Tests (build receipt priceUnit reference sign signed deed)
def title (o : Object) (xs : List Person) : File :=
  ⟨⟨⟨10,xs⟩,⟨20,[]⟩,.another⟩,7,17,9,.agreement,o,1⟩
def hand (o : Object) := receipt 301 4 10 20 1 o
def sample (o : Object) (xs : List Person) (solidarity:=true) :=
  {build (title o xs) [hand o] none solidarity false with quote:=none,fungible:=.unknown}
def work := Object.work 94
def job := sample work [11]
def price := {job with quote:=some ⟨title work [11],job.r.x.asOf,reference,9,.yes⟩}
def pact := {deed with duty:=title work [11],terms:=.personal [(11,.give 90)]}

theorem two :
    Payout.Performance job.r ∧
    External.Schedule.balance job.r.x 11 20 = some 0 ∧
    Magnitude.share job 11 = none ∧ Payout.claim job.r 11 = none ∧
    fraction job 11 = some ⟨1,2⟩ ∧ fraction job 10 = none ∧ fraction job 12 = none ∧
    share job 11 = some ⟨1,2⟩ ∧ fraction price 11 = some ⟨1,2⟩ ∧
    Magnitude.valuation price reference 11 = none ∧
    demand price .inKind 11 = none ∧
    fraction (sample work [11,12]) 11 = some ⟨1,3⟩ ∧
    fraction (sample work [11,12]) 12 = some ⟨1,3⟩ ∧
    fraction (sample (.thing 94) [11]) 11 = some ⟨1,2⟩ ∧
    fraction (sample (.service 94) [11]) 11 = some ⟨1,2⟩ ∧
    fraction RecourseGoods.Tests.goods 11 = some ⟨1,3⟩ ∧
    share RecourseGoods.Tests.goods 11 = some ⟨12,3⟩ := by
  refine ⟨(Payout.performance_iff ..).mp rfl,?_⟩
  repeat' first | apply And.intro | rfl

theorem controls :
    fraction (sample work [11] false) 11 = none ∧
    fraction (build (title work [11]) [hand (.work 95)] none true false) 11 = none ∧
    fraction (build (title work [11]) [hand (.thing 94)] none true false) 11 = none ∧
    fraction {job with r:={job.r with expense:=.no}} 11 = none ∧
    fraction {job with r:={job.r with expense:=.unknown}} 11 = none ∧
    fraction {job with r:={job.r with full:=.unknown}} 11 = none ∧
    fraction (signed (sign pact [10,11]) job) 11 = none ∧
    fraction (signed (sign pact [10]) job) 11 = some ⟨1,2⟩ ∧
    fraction (build (title work [11]) [] none true false) 11 = none := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.RecourseGoods.Burden.Examples
