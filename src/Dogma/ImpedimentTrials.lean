import Dogma.ImpedimentAward
set_option autoImplicit false
namespace Dogma.Impediment.Trials
open Price

def picture : Bond := ⟨7,17,1,.agreement,3,2,.doAct,.thing 81,1⟩
def routes (personal : Bool) (xs : List Route) (c := true) := existsWay picture personal xs c
def way : Route := ⟨7,17,2,6,.thing 81,true,true,1000000⟩
def short := {way with who:=3,possible:=false,cost:=1}
def disaster : Scenario := ⟨false,false,true⟩
def sale : Origin := ⟨picture,⟨1,0⟩,⟨true,true,true⟩⟩
def lost : Loss := ⟨picture,⟨15,2⟩,true,disaster⟩
def t : Moment := ⟨20,0⟩
def nobody : Risk := ⟨false,false,false⟩
def buyer : Risk := ⟨false,true,false⟩
def seller : Risk := ⟨true,false,false⟩
def how (v x) := decideAt v sale lost t x

theorem paths :
    routes false [short,way]=.yes ∧ routes true [short,way]=.no ∧
    routes false [short] false=.unknown ∧
    routes false [short,{way with object:=.thing 82}]=.no ∧
    routes false [short,{way with legal:=false}]=.no ∧
    trial .unknown .unknown .unknown=[[1,0,0],[1,1,1]] ∧
    trial .no .no .no=[[0,1,1]] ∧ trial .no .no .yes=[[0,0,0]] ∧
    trial .unknown .yes .unknown=[[0,1,1]] ∧
    trial .conflict .yes .yes=[] ∧
    bound [⟨true,false,true⟩,⟨false,true,true⟩]=.yes ∧
    bound (grid .unknown .unknown .yes)=.unknown := by
  repeat' first | apply And.intro | rfl

theorem alternative3754 :
    how .oldEnds nobody=some .ended ∧ how .tieRemains nobody=some .ended ∧
    how .oldEnds seller=some .ended ∧ how .tieRemains seller=some .noPerformance ∧
    specific .oldEnds sale lost t seller=0 ∧ specific .tieRemains sale lost t seller=0 ∧
    decideAt .oldEnds {sale with initial:=disaster} lost t nobody=some .never ∧
    decideAt .oldEnds sale {lost with routes:={disaster with permanent:=false}} t nobody=some .ordinary ∧
    decideAt .oldEnds sale {lost with b:={picture with key:=8}} t nobody=some .ordinary ∧
    decideAt .oldEnds sale lost ⟨15,1⟩ nobody=some .ordinary ∧
    decideAt .oldEnds sale lost lost.when nobody=some .ended ∧
    decideAt .oldEnds sale lost ⟨0,1⟩ nobody=none := by
  repeat' first | apply And.intro | rfl

def price : Bond := ⟨8,17,1,.agreement,2,3,.doAct,.money 1,120000⟩
def cash (n : Nat) : Item Delivery := ⟨8,17,⟨8,0⟩,⟨8,2,3,.money 1,n⟩⟩
def deal (n : Nat) : Sale := ⟨sale,price,none,[cash n]⟩
def out : Redress.Loss := ⟨21,17,7,3,2,⟨16,0⟩,true,1,18000⟩
def inCost : Redress.Loss := {out with id:=22,victim:=2,responsibleFor:=3}
def instalment : Item Delivery := ⟨10,17,⟨18,0⟩,⟨21,2,3,.money 1,5000⟩⟩
def due (b r l y : Bool) :=
  let e := {lost with occurred:=l}
  let x := Risk.mk false b y
  let s := deal 120000
  let q := damages sale e t x .creditor out [instalment]
  [(liable sale e t x .creditor).toNat,(liable sale e t x .debtor).toNat,
    specific .oldEnds sale e t x,barred .specificFault s e t x,
    refund s e t x true r,q.getD 0]

theorem p266 (b r l y : Bool) :
    due b r l y=[(l && (b || y)).toNat,0,(!l).toNat,
      if l && b then 120000 else 0,if l && !b && !r then 120000 else 0,
      if l && (b || y) then 13000 else 0] := by
  cases b <;> cases r <;> cases l <;> cases y <;> rfl

def loader : Action :=
  ⟨⟨5,2,17,7,.mandate,true,⟨⟨16,0⟩,.no⟩⟩,false,lost.when,true,true⟩

def consequence (u : Agency) (a : Action) :=
  barred .specificFault (deal 9) lost t ⟨false,charge u lost a,false⟩

theorem agent3766 :
    consequence .loading loader=9 ∧ consequence .accepting loader=0 ∧
    consequence .accepting {loader with empoweredToAccept:=true}=9 ∧
    consequence .loading {loader with caused:=false}=0 ∧
    consequence .loading {loader with representative:={loader.representative with byWhom:=3}}=0 ∧
    barred .specificFault {deal 9 with title:=some ⟨15,1⟩} lost t buyer=0 ∧
    barred .specificFault {deal 9 with paid:=[{cash 9 with time:=⟨15,1⟩}]} lost t buyer=9 ∧
    barred .specificFault {deal 9 with paid:=[{cash 9 with time:=⟨15,3⟩}]} lost t buyer=0 ∧
    barred .specificFault {deal 9 with paid:=[{cash 9 with deal:=11}]} lost t buyer=0 := by
  repeat' first | apply And.intro | rfl

theorem cause3770 :
    barred .specificFault (deal 9) lost t buyer=9 ∧
    barred .specificFault (deal 9) lost t nobody=0 ∧
    barred .anyLoss (deal 9) lost t nobody=9 ∧
    refund (deal 9) lost t nobody false false=0 ∧ refund (deal 9) lost t nobody true false=9 ∧
    refund (deal 9) lost t nobody true true=0 ∧
    barred .specificFault (deal 120006) lost t buyer=120000 ∧
    (receipts (deal 120006) lost).extra=6 ∧
    damages sale lost t buyer .creditor out [instalment]=some 13000 ∧
    damages sale lost t buyer .debtor out [instalment]=none ∧
    damages sale lost t seller .debtor inCost []=some 18000 ∧
    damages sale lost t seller .debtor out []=none ∧
    damages sale lost t buyer .creditor out [instalment,instalment]=none ∧
    damages sale lost t buyer .creditor {out with units:=0} []=none ∧
    uncovered 18000 120000 0 5000=13000 ∧ uncovered 18000 120000 18000 5000=0 := by
  repeat' first | apply And.intro | rfl
def objectAt (count : Nat) (whenTitle : Option Moment) (x : Risk) :=
  let b := {picture with units:=count}
  ascertain .specificFault {deal 9 with owed:={sale with b:=b},title:=whenTitle}
    {lost with b:=b} t x

theorem oneThing :
    objectAt 1 none buyer=some 9 ∧ objectAt 1 none nobody=some 0 ∧
    objectAt 0 none buyer=none ∧ objectAt 2 none buyer=none ∧
    objectAt 1 (some ⟨15,1⟩) buyer=none ∧ objectAt 1 (some ⟨15,2⟩) buyer=none ∧
    objectAt 1 (some ⟨15,3⟩) buyer=none ∧
    (receipts {deal 9 with title:=some ⟨15,3⟩} lost).credited=9 ∧
    barred .specificFault {deal 9 with counter:={price with source:=2}} lost t buyer=0 := by
  repeat' first | apply And.intro | rfl

end Dogma.Impediment.Trials
