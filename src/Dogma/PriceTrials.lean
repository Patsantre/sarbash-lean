import Dogma.PriceQuotes
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Injury.Price.Trials
open Redress.Fault.Trials (day)
def site (n : Nat) := {Venue.delivered with category:=.goods (.deliver (if n=0 then 7 else n))}
def one : Need := ⟨11,9,1⟩
def q (p d x : Nat) : Quote := ⟨11,p,9,d,x,⟨d,0⟩⟩
def quotes := [q 7 5 5,q 7 6 6,q 21 6 4,q 7 8 8,q 7 9 7]
def filed : Case := ⟨site 0,none,none,some (day 6),none,false,none⟩
def tender := {filed with performance:=some (day 5),receipt:=some (day 8)}
def court := {filed with concluded:=some (day 9),grounds:=true}
def special (k : Event) := {court with special:=some ⟨k,7,5⟩}
def results (c v a r) := (assess v a r c (day 10) one quotes).map Prod.snd
def readings (c r) := results c .quotation .payment r

theorem dates :
    Venue.place filed.venue=[7] ∧ filed.venue.creditorHomeAtBirth.address=21 ∧
    readings filed .paragraph=[.priced 6 6] ∧
    readings {filed with venue:=site 21} .paragraph=[.priced 4 4] ∧
    readings {filed with venue:=Venue.setAddress Venue.delivered 21} .paragraph=[] ∧
    results tender .explanation .payment .paragraph=[.priced 5 5] ∧
    readings tender .paragraph=[.priced 8 8] ∧
    results tender .quotation .freeze .paragraph=[.priced 6 6] ∧
    readings {tender with suit:=none} .paragraph=[.priced 8 8] ∧
    readings {filed with suit:=none} .paragraph=[] ∧
    readings court .paragraph=[.priced 6 6,.priced 7 7] ∧
    readings {court with grounds:=false} .paragraph=[.priced 6 6] ∧
    readings {court with concluded:=some (day 5)} .paragraph=[] ∧
    readings (special .clause) .paragraph=[.priced 5 5] ∧
    readings (special .clause) .sentence=[.priced 5 5,.priced 7 7] ∧
    readings (special .act) .paragraph=[.priced 5 5] ∧
    readings (special .law) .paragraph=[.priced 5 5] ∧
    readings (special .filed) .paragraph=[] := by decide

def each (qs : List Quote) := (assess .quotation .payment .paragraph filed (day 6) one qs).map Prod.snd
def pieces (x y : Nat) :=
  (portions .payment .paragraph {court with receipt:=some (day 5)}
    (day 10) {one with quantity:=x} quotes y).map fun r => (r.1.2,r.2.2)
theorem differences :
    each [q 7 6 0]=[.priced 0 0] ∧ each []=[.noQuote] ∧
    each [q 7 6 6,q 7 6 6]=[.priced 6 6] ∧ each [q 7 6 6,q 7 6 7]=[.inconsistent] ∧
    each [{q 7 6 6 with known:=⟨6,1⟩}]=[.noQuote] ∧
    each [{q 7 6 6 with currency:=2},q 7 6 7]=[.priced 7 7] ∧
    pieces 3 1=[(.priced 5 5,.priced 6 12),(.priced 5 5,.priced 7 14)] ∧
    pieces 3 0=[] ∧ pieces 3 3=[] := by decide

def market := [q 1 6 10,q 1 8 12,q 2 8 15,{q 3 8 50 with currency:=1}]
def base (b p : Nat) : Case :=
  {filed with venue:=site 1,special:=if b==1 then some ⟨.clause,p,8⟩ else none}

def row (b p s : Nat) : List Nat :=
  match assess .quotation .payment .paragraph (base b p) (day s) {one with quantity:=2} market with
  | [] => [2,0,0,0]
  | [(d,.noQuote)] => [3,d.place,d.date,0]
  | [(d,.priced _ k)] => [1,d.place,d.date,k]
  | _ => []
theorem choice :
    row 0 2 7=[1,1,6,20] ∧ row 1 2 7=[2,0,0,0] ∧ row 1 2 8=[1,2,8,30] ∧
    row 1 1 8=[1,1,8,24] ∧ row 1 3 8=[3,3,8,0] := by decide
def stores := {filed.venue with category:=.goods (.short true
  [{Venue.store 1 with place:=7},{Venue.store 1 with place:=21}] false)}
def partFile := {filed with venue:=stores,receipt:=some (day 5)}
def splitCost (c : Case) :=
  (portions .payment .paragraph c (day 10) {one with quantity:=2} (q 21 5 9::quotes) 1).map
    (fun row => (row.1.1.place,row.1.2,row.2.1.place,row.2.2))

theorem markets :
    Venue.place stores=[7,21] ∧
    splitCost partFile=[(7,.priced 5 5,7,.priced 6 6),(21,.priced 9 9,21,.priced 4 4)] ∧
    splitCost {partFile with receipt:=some (day 1)}=[] ∧
    readings {filed with suit:=some (day 1)} .paragraph=[] ∧
    readings {filed with suit:=some ⟨2,0⟩} .paragraph=[] ∧
    readings {filed with suit:=some ⟨2,1⟩} .paragraph=[.noQuote] ∧
    readings {filed with performance:=some (day 1)} .paragraph=[] ∧
    readings {filed with special:=some ⟨.clause,7,1⟩} .paragraph=[.noQuote] := by
  repeat' first | apply And.intro | rfl
def withPrice := {court with receipt:=some (day 5),special:=some ⟨.clause,21,6⟩}
def bothPrices (c : Case) (v : PlaceChoice) (r : Reach) :=
  (byPortion v .payment r c (day 10) {one with quantity:=2} (q 21 5 9::quotes) 1).map
    (fun row => (row.1.1.place,row.1.2,row.2.1.place,row.2.2))

theorem specialCourt :
    let ordinary := (21,Result.priced 4 4,21,Result.priced 4 4)
    bothPrices withPrice .common .sentence=[ordinary] ∧
    bothPrices withPrice .specialThenCourt .sentence=[ordinary,(21,.priced 4 4,7,.priced 7 7)] ∧
    bothPrices withPrice .specialThenCourt .paragraph=[ordinary] ∧
    bothPrices {withPrice with grounds:=false} .specialThenCourt .sentence=[ordinary] ∧
    bothPrices partFile .specialThenCourt .sentence=splitCost partFile := by
  intro ordinary; repeat' first | apply And.intro | rfl

end Dogma.Injury.Price.Trials
