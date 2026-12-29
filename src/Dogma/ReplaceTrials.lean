import Dogma.ReplaceMarket
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Dogma.Injury.Replace.Trials
open Redress
open Redress.Chattel.Trials (a breach)
open Redress.Fault.Trials (day)
def stop : Moment := ⟨8,2⟩
def contract : Contract :=
  ⟨a.debt,{Venue.delivered with claim:=a.debt},stop,stop,true,some breach.event,.yes,1,8⟩
def newDeal : NewDeal := ⟨6,11,12,6,4,.thing 81,.thing 81,⟨10,2⟩,⟨10,2⟩,.yes,.yes,1,1,11⟩
def r : Request := ⟨.quotation,.subsequent,.full,.rest,.group⟩
def newPrice (k p : Nat) : Spot := ⟨k,target contract,.thing 81,1,stop,day 10,true,p⟩
def far : Elsewhere := ⟨12,.yes,.yes,day 10,1,0,7,target contract,1,stop⟩
def outside := newPrice 12 6
def held := {contract with each:=4}
def different := {held with early:=false,incident:=none,caused:=.no}
def amounts (p c d qs y) :=
  (run p c (day 11) (day 11) d qs y).map Report.additional
def concretePrice (d : NewDeal) := amounts r contract (.agreed d) [] none
def prices (qs x) := amounts r held .absent qs (some x)
def other := {a.debt with object:=.right 81}
def right := {contract with duty:=other, venue:={Venue.misc with claim:=other}}
theorem single :
    concretePrice newDeal=[3] ∧ concretePrice {newDeal with each:=6}=[0] ∧
    gap .distance 8 6 0=2 ∧ gap .seller 8 6 0=2 ∧
    concretePrice {newDeal with seller:=2}=[] ∧ concretePrice {newDeal with victim:=5}=[] ∧
    concretePrice {newDeal with comparable:=.unknown}=[] ∧
    concretePrice {newDeal with replaces:=.no}=[] ∧
    concretePrice {newDeal with agreed:=⟨8,1⟩}=[] ∧
    amounts {r with time:=.fromBreach} contract (.agreed {newDeal with agreed:=⟨8,1⟩}) [] none=[3] ∧
    amounts r right (.agreed newDeal) [] none=[] ∧
    amounts {r with reading:=.explanation} right (.agreed newDeal) [] none=[] ∧
    amounts {r with reading:=.explanation} right
      (.agreed {newDeal with before:=.right 81,product:=.right 81}) [] none=[3] := by decide

theorem market :
    prices [outside] far=[3] ∧ prices [outside] {far with absent:=.unknown}=[] ∧
    prices [outside] {far with reasonable:=.no}=[] ∧ prices [outside] {far with other:=2}=[5] ∧
    prices [outside,newPrice 7 5] far=[1] ∧
    prices [outside,newPrice 7 5,newPrice 7 6] far=[] ∧
    prices [{outside with atTime:=⟨8,1⟩}] far=[] ∧
    prices [{outside with known:=day 12}] far=[] ∧
    amounts r different .absent [outside] (some far)=[] ∧
    amounts {r with context:=.isolated} different .absent [outside] (some far)=[3] ∧
    amounts r held .uncertain [outside] (some far)=[] ∧
    amounts {r with plan:=.spotOnly} held (.agreed newDeal) [outside] (some far)=[] := by decide

def adjacent := {newPrice 7 5 with product:=.thing 82}
def early := {contract with stopped:=day 1,known:=day 1,incident:=some ⟨0,2⟩}
def onDay (p : Nat) := {contract with incident:=some ⟨2,p⟩}

theorem atOrigin :
    amounts r early (.agreed newDeal) [] none=[] ∧
    amounts {r with time:=.fromBreach} early (.agreed newDeal) [] none=[] ∧
    amounts r (onDay 0) (.agreed newDeal) [] none=[] ∧
    amounts r (onDay 1) (.agreed newDeal) [] none=[3] ∧
    amounts {r with context:=.isolated} {early with incident:=none} .absent
      [{newPrice 7 11 with atTime:=day 1}] none=[] ∧
    concretePrice {newDeal with oldDeal:=9}=[] ∧
    concretePrice {newDeal with before:=.thing 82}=[] ∧
    concretePrice {newDeal with product:=.thing 82}=[3] ∧
    concretePrice {newDeal with product:=.service 81}=[] := by decide

theorem comparable :
    prices [outside,adjacent] far=[1] ∧ prices [adjacent,outside] far=[1] ∧
    prices [outside,{adjacent with comparable:=false}] far=[3] ∧
    prices [outside,{adjacent with product:=.work 82}] far=[3] ∧
    prices [outside,{adjacent with against:={adjacent.against with deal:=9}}] far=[3] ∧
    prices [outside,adjacent,newPrice 7 6] far=[] := by decide

def twoPlaces := {held with venue:={held.venue with category:=Price.Trials.stores.category}}
def toOther := {far with destination:=21}
def full (qs : List Spot) (k : Elsewhere := toOther) :=
  (run r twoPlaces (day 11) (day 11) .absent qs (some k)).map fun x => (x.additional,x.via)
def local5 : Index := ⟨7,5,0,7⟩
def abroad : Index := ⟨12,6,1,21⟩

theorem throughBoth :
    Venue.place twoPlaces.venue=[7,21] ∧
    full [newPrice 7 5,outside]=[(1,some local5),(3,some abroad)] ∧
    full [newPrice 7 5,outside] far=[(1,some local5)] ∧
    full [newPrice 7 5,newPrice 7 6,outside]=[(3,some abroad)] ∧
    bySite twoPlaces (day 11) [newPrice 7 5,newPrice 7 6,outside] (some toOther)=
      [(7,none),(21,some abroad)] ∧
    full [outside] {toOther with destination:=9}=[] ∧
    full [outside] {toOther with currency:=2}=[] ∧
    full [outside] {toOther with against:={toOther.against with deal:=5}}=[] ∧
    full [outside] {toOther with onDate:=⟨8,1⟩}=[] ∧
    sum .group 4 0 0 3 abroad.price abroad.costs=9 := by
  repeat' first | apply And.intro | rfl

def separate (d : NewDeal) (b : Bond) :=
  Resale.covered b && d.contract != b.deal && d.seller != b.creditor && d.product==b.object

theorem separation (d b) : separate d b=true ↔
    Resale.covered b=true ∧ d.contract≠b.deal ∧ d.seller≠b.creditor ∧ d.product=b.object := by
  simp [separate,and_assoc]



def chain (d : NewDeal) (toBuyer : Bond) (linked reasonable : Bool)
    (paid : List (Item Delivery)) (head : Key) : Option Nat := do
  let [z] := run r contract (day 11) (day 11) (.agreed d) [] none | none
  if !(separate d toBuyer && Trace.ordered paid && d.agreed==newDeal.agreed) then none else
    let n ← Resale.fee toBuyer d.agreed 2
    let x := Resale.laterLoss toBuyer (n/10000) (linked && reasonable) paid
    if head != x.id then none else
    let entry := Value.Line.mk x.id (day 10) (relevant breach (day 11) x) .incurred x.units
    let pricing := Value.Line.mk 1 d.known true .incurred z.additional
    Value.cost [pricing,entry] (day 11)

theorem ordinary (d b l g xs head n) (h : chain d b l g xs head=some n) :
    b.basis=.agreement ∧ d.contract≠b.deal ∧ d.seller≠b.creditor ∧ d.product=b.object := by
  have ok : separate d b=true := by
    cases a : separate d b
    · unfold chain at h
      split at h <;> simp [a] at h
    · rfl
  obtain ⟨q,w⟩ := (separation ..).mp ok
  exact ⟨((Resale.covered_iff ..).mp q).1,w⟩

theorem sameHead (d b l g xs head n) (h : chain d b l g xs head=some n) : head=43 := by
  by_cases r : head=43
  · exact r
  unfold chain at h
  split at h <;> simp [r,Resale.laterLoss,bind,Option.bind_eq_some] at h

def payments (ps : List (Item Delivery)) :=
  Trace.snapshot ps Resale.next.deal (day 11)



def splitFee (ps : List (Item Delivery)) :=
  let a := Resale.standing Resale.next 2 (payments ps)
  (a.credited,a.openAmount,chain newDeal Resale.next true true (payments ps) 43)

def checkedFee (ps : List (Item Delivery)) := do
  let (n,m,value) := splitFee ps
  let z ← value
  return (n,m,z)

theorem localFee (xs ys) (e : payments xs=payments ys) :
    splitFee xs=splitFee ys ∧ checkedFee xs=checkedFee ys := by
  simp only [checkedFee,splitFee,e,and_self]

theorem orderedPayment (d b l g xs head n) (h : chain d b l g xs head=some n) :
    Trace.Admissible xs := by
  rw [←Trace.ordered_iff]
  cases k : Trace.ordered xs
  · unfold chain at h
    split at h <;> simp [k] at h
  rfl

theorem receipt (ps n m z) : checkedFee ps=some (n,m,z) ↔
    Trace.Admissible (payments ps) ∧
    (Resale.standing Resale.next 2 (payments ps)).credited=n ∧
    (Resale.standing Resale.next 2 (payments ps)).openAmount=m ∧ n+m=2 ∧
    chain newDeal Resale.next true true (payments ps) 43=some z := by
  simp only [checkedFee,splitFee,bind,Option.bind_eq_some,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨_,p,rfl,rfl,rfl⟩
    exact ⟨orderedPayment _ _ _ _ _ _ _ p,rfl,rfl,
      (Resale.realized Resale.next 2 true (payments ps)).2.2,p⟩
  rintro ⟨_,a,b,_,q⟩
  exact ⟨_,q,by rw [a,b];rfl⟩

theorem unrelated :
    let p := Resale.posting 6 9 1
    splitFee [p,{p with deal:=20}]=(1,1,some 5) ∧
    splitFee [{p with time:=day 12},p]=(1,1,some 5) ∧
    checkedFee [p,p]=none ∧
    checkedFee [p,{p with time:=⟨10,4⟩}]=none ∧
    checkedFee [p,{p with uid:=58,time:=⟨10,4⟩}]=some (2,0,5) ∧
    checkedFee [Resale.posting 6 8 1]=some (0,2,5) ∧
    checkedFee [{p with what:={p.what with forKey:=16}}]=some (0,2,5) := by
  repeat' first | apply And.intro | rfl

theorem externalFee :
    splitFee []=(0,2,some 5) ∧
    splitFee [Resale.posting 6 9 1]=(1,1,some 5) ∧
    splitFee [Resale.posting 6 9 2]=(2,0,some 5) ∧
    splitFee [Resale.posting 8 9 2]=(0,2,some 5) ∧
    (splitFee [Resale.posting 6 9 2,Resale.posting 6 9 2]).2.2=none ∧
    chain newDeal Resale.next true true [] 16=none ∧
    chain newDeal Resale.next true true [] 1=none := by
  repeat' first | apply And.intro | rfl

theorem further :
    chain newDeal Resale.next true true [] 43=some 5 ∧
    chain newDeal Resale.next true true [Resale.posting 6 9 1] 43=some 5 ∧
    chain newDeal Resale.next true true [Resale.posting 6 9 2] 43=some 5 ∧
    chain newDeal Resale.next true true [] 1=none ∧
    chain newDeal Resale.next false true [] 43=some 3 ∧
    chain newDeal Resale.next true false [] 43=some 3 ∧
    chain newDeal {Resale.next with debtor:=7} true true [] 43=none ∧
    chain {newDeal with contract:=15} Resale.next true true [] 43=none ∧
    chain {newDeal with seller:=9} Resale.next true true [] 43=none ∧
    chain {newDeal with product:=.thing 82} Resale.next true true [] 43=none ∧
    chain newDeal {Resale.next with basis:=.statute} true true [] 43=none ∧
    chain {newDeal with each:=7} Resale.next true true [] 43=some 2 := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Replace.Trials
