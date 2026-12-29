import Dogma.TreasuryBalance
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Dogma.Edict.Treasury.Tests
open Export
def prior : Claim :=
  ⟨Revival.Cargo.file false false true,dispatches,2,3,82,true,.storage,
    ⟨25,17,40,3,82,day 14,true,1,6⟩,.each,Revival.Tests.rule .removal⟩
def changed (k : Revival.Cause) :=
  let f := prior.caseFile
  {prior with caseFile:={f with events:={f.events with liftedBy:={endOf prior with result:=k}}}}
def repealed := changed .repeal
def receipt (p n : Nat) : Item Delivery := ⟨1,17,day 18,⟨25,p,3,.money 1,n⟩⟩
def short (a : Claim) (xs : List (Item Delivery)) := due .alsoRepeal a (day 20) true true xs
def changePerson (p : Person) := {prior with claimant:=p,cost:={prior.cost with victim:=p}}
def large := {prior with cost:={prior.cost with units:=25000}}

theorem contrast3785 :
    chapter prior (day 8)=true ∧ chapter prior (day 6)=false ∧
    due .alsoRepeal repealed (day 20) true true []=some 6 ∧
    due .judgment repealed (day 20) true true []=none ∧
    due .judgment prior (day 20) true true []=some 6 ∧
    due .alsoRepeal prior (day 14) true true []=none ∧
    status .alsoRepeal repealed (day 20) .no true=.no ∧
    status .alsoRepeal repealed (day 20) .unknown true=.unknown ∧
    status .alsoRepeal repealed (day 20) .conflict true=.conflict ∧
    status .alsoRepeal repealed (day 20) .yes false=.no ∧
    status .judgment repealed (day 20) .yes true=.no ∧
    status .judgment prior (day 20) .yes true=.yes := by
  repeat' first | apply And.intro | rfl

theorem once :
    short prior []=some 6 ∧ short prior [receipt 82 2]=some 4 ∧
    short repealed [receipt 82 6]=some 0 ∧
    short prior [receipt 82 2,receipt 82 2]=none ∧
    short prior [receipt 81 6]=some 6 ∧
    short prior [{receipt 82 6 with time:=day 13}]=some 6 ∧
    short prior [{receipt 82 6 with time:=day 21}]=some 6 ∧
    short prior [{receipt 82 6 with what:={ (receipt 82 6).what with forKey:=7 }}]=some 6 ∧
    short large [receipt 82 5000]=some 20000 ∧
    short {prior with head:=.priceReceived} []=none ∧
    short {prior with respondent:=81} []=none ∧
    short (changePerson 4) []=some 6 ∧ short (changePerson 9) []=none ∧
    short {prior with claimant:=4} []=none := by
  repeat' first | apply And.intro | rfl

def altered (x : Redress.Loss) := short {prior with cost:=x} []
theorem delivery :
    short {prior with shippedGoods:=dispatches.take 2} []=some 6 ∧
    short {prior with shippedGoods:=dispatches.take 2 ++ [shipment 17 2 6,shipment 18 9 10]} []=some 6 ∧
    short {prior with shippedGoods:=[shipment 8 0 6]} []=none ∧
    short {prior with shippedGoods:=[shipment 12 2 4]} []=none ∧
    short {prior with index:=6} []=none ∧
    altered {prior.cost with atTime:=day 9}=none ∧
    altered {prior.cost with atTime:=⟨14,1⟩}=some 6 ∧
    altered {prior.cost with atTime:=day 15}=none ∧
    altered {prior.cost with linked:=false}=none ∧
    altered {prior.cost with obligation:=44}=none ∧
    altered {prior.cost with responsibleFor:=81}=none := by
  repeat' first | apply And.intro | rfl
def refused : Claim :=
  {prior with caseFile:={prior.caseFile with refusals:=[Revival.Tests.refuse (day 16)]}}
def ask (a : Claim) (xs := ([] : List (Item Delivery))) :=
  consider .alsoRepeal a (day 20) true true xs
def noDelivery : Claim := {refused with shippedGoods:=dispatches.take 2}
theorem refusal :
    ask refused=.incompatibleDelivery .refused ∧
    ask {refused with interval:={refused.interval with days:=0}}=.reviewed .restored (some 6) ∧
    ask {refused with revival:=.literal}=.reviewed .restored (some 6) ∧
    ask noDelivery=.reviewed .refused (some 6) ∧
    ask noDelivery [receipt 82 2]=.reviewed .refused (some 4) ∧
    ask {noDelivery with respondent:=81}=.reviewed .refused none ∧
    ask prior=.reviewed .restored (some 6) ∧
    ask {prior with shippedGoods:=dispatches.take 2}=.reviewed .restored (some 6) := by
  repeat' first | apply And.intro | rfl
def laterCargo := {prior with shippedGoods:=dispatches.take 2 ++ [shipment 17 2 6,shipment 18 9 10]}
def wired (id : Key) (time : Moment := day 18) := {receipt 82 2 with uid:=id,time:=time}

theorem independentReceipt :
    short laterCargo []=some 6 ∧ short laterCargo [wired 18]=none ∧
    short laterCargo [wired 17]=none ∧ short laterCargo [wired 19]=some 4 ∧
    short laterCargo [wired 19 (day 17)]=some 4 ∧
    short laterCargo [wired 18 (day 21)]=some 6 ∧
    short laterCargo [{wired 18 with deal:=19}]=some 6 ∧
    (claim .alsoRepeal laterCargo (day 20) true true).isSome=true := by
  repeat' first | apply And.intro | rfl
def separate19 := {wired 19 (day 19) with deal:=19}
def tomorrow19 := wired 19 (day 21)
theorem localIds :
    short laterCargo [wired 19,separate19]=some 4 ∧
    short laterCargo [separate19,wired 19]=some 4 ∧
    short laterCargo [wired 19,tomorrow19]=some 4 ∧
    short laterCargo [tomorrow19,wired 19]=some 4 ∧
    short laterCargo [wired 19,wired 19 (day 19)]=none ∧
    short laterCargo [wired 19,wired 20 (day 19)]=some 2 ∧
    short laterCargo [wired 19,separate19,wired 20 (day 19)]=some 2 ∧
    due .alsoRepeal laterCargo (day 21) true true [wired 19,tomorrow19]=none ∧
    due .alsoRepeal laterCargo (day 21) true true [wired 19,{tomorrow19 with uid:=20}]=some 2 := by
  repeat' first | apply And.intro | rfl
end Dogma.Edict.Treasury.Tests
