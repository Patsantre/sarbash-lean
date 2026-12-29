import Dogma.RightBeforeSuretyBridge
import Dogma.PleaBargainTests
import Dogma.EstateTrials

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

namespace Dogma.Personal.RightBeforeSurety.Tests
open Plea.Bargain (submit protection)
open Plea.Bargain.Tests (sale got clause)
open Promise.Window (names future)
open Dogma.Offset.Hearing.Opinion.Limit

def receive (n : Nat) := if n=0 then [] else [got n]

def file (g : Nat) (events : List (Item Delivery) := []) (quantity := 9)
    (t := Moment.mk 5 0) : Plea.Bargain.History :=
  let x := Plea.Bargain.Tests.contract {sale with price:=9} quantity
  {x with record:={x.record with events:=receive g ++ events,atTime:=t}}

def bill (n : Nat) : Item Delivery := ⟨81,11,⟨4,1⟩,⟨7,0,1,.money 1,n⟩⟩

def sample (g : Nat) := current (file g)
def demand (n : Nat) : Promise.Suit := ⟨1,2,100,7,.money 1,n⟩
def day (d : Nat) : Input := {sample 9 with cut:=⟨d,1⟩}
def atEnd := sample 9
def fewer := sample 8
def noneGiven := sample 0



theorem dates :
    valid (day 1)=true ∧ born (day 1)=false ∧ debt (day 1)=0 ∧
    claim (day 1) future 9=none ∧
    debt (day 2)=9 ∧ accepted (day 2)=0 ∧
    accepted (day 3)=9 ∧ due (day 3)=false ∧ inspect (day 3) 9=some .inactive ∧
    due (day 4)=true ∧ delayed (day 4)=false ∧ inspect (day 4) 9=some .inactive ∧
    delayed atEnd=true ∧ claim atEnd future 9=some (demand 9) ∧
    claim atEnd {future with signed:=⟨2,0⟩} 9=none ∧
    claim atEnd {names with signed:=⟨2,0⟩} 9=some (demand 9) := by
  repeat' first | apply And.intro | rfl



theorem judicial :
    debt noneGiven=9 ∧ due noneGiven=true ∧ delayed noneGiven=true ∧
    court noneGiven 1=some .insufficient ∧
    inspect noneGiven 1=some (.doubtful .exchange) ∧
    inspect noneGiven 9=some (.doubtful .exchange) ∧
    claim noneGiven names 1=none ∧
    debt fewer=9 ∧ court fewer 9=some .insufficient ∧ court fewer 8=some .pass ∧
    inspect fewer 9=some (.doubtful .exchange) ∧ claim fewer names 8=some (demand 8) ∧
    inspect atEnd 9=some .supported ∧ claim atEnd names 9=some (demand 9) := by
  repeat' first | apply And.intro | rfl

theorem no_calendar_default :
    Promise.recover names (Plea.Bargain.apparent (file 0)) ⟨5,0⟩=some (demand 9) ∧
    (portion noneGiven 9).file.defaultAt=none ∧
    Promise.recover names (portion noneGiven 9) ⟨5,0⟩=none ∧
    (portion fewer 9).file.defaultAt=none ∧
    (portion fewer 8).file.defaultAt=some ⟨5,0⟩ ∧
    Promise.recover names (portion fewer 8) ⟨5,0⟩=some (demand 8) := by
  repeat' first | apply And.intro | rfl

theorem previous :
    protection (file 0)=9 ∧ protection (file 8)=1 ∧
    submit (file 0) names .combined clause .silent 9=some ⟨8,9,9,true,0⟩ ∧
    submit (file 0) names .combined clause .admittedDebt 0=some ⟨8,0,9,true,9⟩ ∧
    submit (file 8) names .combined clause .waivedObjections 1=some ⟨8,1,1,true,8⟩ ∧
    submit (file 8) names .combined clause .silent 0=some ⟨8,0,1,true,9⟩ ∧
    submit (file 8) names .combined clause .silent 2=none ∧
    claim fewer names 9=none ∧
    claim (sample 1) names 9=none ∧
    claim (current (file 1 [] 1)) names 9=some (demand 9) := by
  repeat' first | apply And.intro | rfl

def limited := {names with guaranty:={names.guaranty with totalPaymentLimit:=some 6}}
def pay (g p : Nat) := current (file g [bill p])

theorem residual :
    submit (file 8) limited .combined clause .silent 1=some ⟨8,1,1,true,6⟩ ∧
    claim fewer limited 6=some (demand 6) ∧ claim fewer limited 7=none ∧
    claim fewer {limited with spent:=1} 6=none ∧
    claim fewer {limited with spent:=1} 5=some (demand 5) ∧
    debt (pay 8 3)=6 ∧ claim (pay 8 3) names 5=some (demand 5) ∧
    inspect (pay 8 3) 6=some (.doubtful .exchange) ∧
    debt (pay 8 8)=1 ∧ inspect (pay 8 8) 1=some (.doubtful .exchange) ∧
    debt (pay 9 9)=0 ∧ delayed (pay 9 9)=false ∧ inspect (pay 9 9) 1=some .inactive ∧
    claim (pay 9 9) names 1=none ∧ inspect (pay 9 10) 1=none := by
  repeat' first | apply And.intro | rfl

def omission : DefaultTime.Block := ⟨7,11,1,0,⟨4,0⟩,none,.omission .terms true⟩
def blocked : Input := {atEnd with blocks:=[omission],readyWithHelp:=true,noOtherWay:=true}

theorem cause :
    due blocked=true ∧ debt blocked=9 ∧ court blocked 9=some .pass ∧
    prevented blocked=true ∧ delayed blocked=false ∧ inspect blocked 9=some .inactive ∧
    claim blocked names 9=none ∧
    claim {blocked with readyWithHelp:=false} names 9=some (demand 9) ∧
    claim {blocked with noOtherWay:=false} names 9=some (demand 9) ∧
    claim {blocked with blocks:=[{omission with key:=8}]} names 9=some (demand 9) ∧
    claim {blocked with blocks:=[{omission with cured:=some ⟨5,0⟩}]} names 9=some (demand 9) := by
  repeat' first | apply And.intro | rfl

def plea : Court.Plea := ⟨33,cash atEnd,0,⟨7,1⟩⟩
def heard (xs : List Court.Plea) (last := 6) : Input :=
  {current (file 9 [] 9 ⟨8,0⟩) with process:=some ⟨33,last,⟨7,0⟩,xs⟩}



theorem limitation :
    claim (heard []) names 9=some (demand 9) ∧
    debt (heard [plea])=9 ∧ delayed (heard [plea])=true ∧
    court (heard [plea]) 9=some .pass ∧
    inspect (heard [plea]) 9=some (.doubtful .limitation) ∧
    claim (heard [plea]) names 9=none ∧
    claim (heard [plea] 7) names 9=some (demand 9) ∧
    claim (heard [{plea with byParty:=2}]) names 9=some (demand 9) ∧
    claim (heard [{plea with docket:=34}]) names 9=some (demand 9) ∧
    claim (heard [{plea with bond:={plea.bond with units:=8}}]) names 9=some (demand 9) ∧
    claim (heard [{plea with when:=⟨7,0⟩}]) names 9=some (demand 9) ∧
    claim (heard [{plea with when:=⟨8,1⟩}]) names 9=some (demand 9) := by
  repeat' first | apply And.intro | rfl

theorem boundary :
    inspect (current {(file 9) with dueDay:=3}) 1=none ∧
    inspect (current {(file 9) with buyer:=(file 9 [] 1).buyer}) 1=none ∧
    inspect (current (file 9 [got 9])) 1=none ∧
    inspect (current (file 9 [{bill 1 with deal:=12}])) 1=none ∧
    inspect (current (file 10)) 1=none ∧
    inspect atEnd 0=some .inactive ∧ inspect atEnd 10=some .inactive ∧
    claim atEnd {names with guaranty:={names.guaranty with id:=8}} 9=none ∧
    claim atEnd {names with guaranty:={names.guaranty with debtor:=5}} 9=none ∧
    claim atEnd {names with guaranty:={names.guaranty with activeOn:=fun d => decide (d<5)}} 9=none ∧
    claim atEnd {names with guaranty:={names.guaranty with route:=.subsidiary}} 9=none := by
  repeat' first | apply And.intro | rfl



theorem no_automatic_plea :
    ¬ ∀ x r, inspect (current x) 9=some (.doubtful .exchange) →
      submit x names .combined clause .silent 0=some r → r.left=0 := by
  intro reduce
  have bad := reduce (file 0) ⟨8,0,9,true,9⟩ rfl rfl
  cases bad



theorem same_sale_counterexample :
    ∃ a b, Facts a ∧ Facts b ∧ a.sale=b.sale ∧ a.cut=b.cut ∧
      debt a=debt b ∧ due a=due b ∧ delayed a=delayed b ∧ court a 9=court b 9 ∧
      inspect a 9=some .supported ∧ inspect b 9=some (.doubtful .limitation) := by
  exact ⟨heard [],heard [plea],(valid_iff _).mp rfl,(valid_iff _).mp rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩



theorem witness :
    Facts fewer ∧ Ground fewer 8 ∧
    Coverage fewer names 8 ∧
    claim fewer names 8=some ⟨1,2,100,7,.money 1,8⟩ := by
  have h : claim fewer names 8=some (demand 8) := rfl
  obtain ⟨g,_,w,_⟩ := (claim_iff ..).mp h
  exact ⟨g.1,g,w,h⟩

open Transfer.Inheritance.Trial




theorem estate :
    exposure (book 50)=some 50 ∧
    Transfer.Inheritance.assess (book 50) beforeDeath=some (4,2,true,false,50,0,50,40,50) ∧
    Transfer.Inheritance.assess (book 50)
      {beforeDeath with estate:={beforeDeath.estate with spentElsewhere:=40}}=
        some (4,2,true,false,50,0,50,0,50) := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.RightBeforeSurety.Tests
