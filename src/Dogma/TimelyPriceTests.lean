import Dogma.TimelyPriceEntry
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 5500000
namespace Dogma.Cession.Bargains.PriceTime.Tests
open Obligations.ClaimTransfer Obligations.ClaimTransfer.Bargain

def paid (id n : Nat) (t : Stamp) (v := 1) (who := 6) : Receipt :=
  ⟨11,id,t,⟨v,who,3,.money 1,n,false⟩⟩
def a := paid 51 29 ⟨5,0⟩
def last := paid 52 41 ⟨7,0⟩
def seventh : Stamp := ⟨7,0⟩
def sixth : Stamp := ⟨6,0⟩
def seen : Stamp := ⟨25,0⟩

def bargain (due : Stamp) (es : List Receipt := [a,last])
    (kind : Closing Key := .onFullPrice) : Sale :=
  let b := Trials.exampleBook kind 0
  {b with
    contract:={b.contract with basis:=.sale (.money 1) (.fixed 70),considerationDue:=some due}
    rights:=[Prospect.Archive.asset 7 3 100 1]
    facts:={b.facts with payments:=es}}

def read (b : Sale) (t := seventh) (v := Clause.byDeadline) := do
  let z ← calculate b t seen v
  let p ← z.sheet.consideration
  let [r] := z.sheet.positions | none
  return (z.decision,p.received,p.balance,p.fullyPaidOn,r.holder,r.original,r.assigned)


theorem deadline :
    Trials.result (bargain sixth) 7=some [0,100,0] ∧
    Trials.result (bargain seventh) 7=some [0,100,0] ∧
    (bargain sixth).priceDuty sixth seen (fun o n => (o,n)) true=
      .ok (some ⟨6,3,.perform (.money 1,41)⟩) ∧
    (bargain seventh).priceDuty sixth seen (fun o n => (o,n)) true=.ok none ∧
    read (bargain sixth) seventh .onPayment=some (.ready seventh,70,some 0,some seventh,some 6,0,100) ∧
    read (bargain seventh)=some (.ready seventh,70,some 0,some seventh,some 6,0,100) ∧
    read (bargain sixth)=some (.missed,70,some 0,some seventh,some 3,100,0) := by
  repeat' first | apply And.intro | rfl

theorem inDay :
    read (bargain seventh) ⟨6,9⟩=some (.awaiting,29,some 41,none,some 3,100,0) ∧
    read (bargain ⟨6,9⟩) ⟨6,9⟩=some (.missed,29,some 41,none,some 3,100,0) ∧
    read (bargain seventh [a,paid 52 41 ⟨7,1⟩]) seventh=
      some (.missed,29,some 41,none,some 3,100,0) ∧
    read (bargain seventh [a,paid 52 41 ⟨7,1⟩]) ⟨7,1⟩=
      some (.missed,70,some 0,some ⟨7,1⟩,some 3,100,0) ∧
    read (bargain seventh [a,paid 52 40 seventh])=
      some (.missed,69,some 1,none,some 3,100,0) ∧
    read (bargain seventh [last,a,last,paid 56 3 ⟨8,2⟩]) ⟨9,0⟩=
      some (.ready seventh,73,some 0,some seventh,some 6,0,100) := by
  repeat' first | apply And.intro | rfl

theorem receipt :
    read (bargain seventh [a,paid 52 41 seventh 2])=
      some (.missed,29,some 41,none,some 3,100,0) ∧
    read (bargain seventh [a,paid 52 41 seventh 1 5])=none ∧
    read (bargain seventh [a,last,paid 52 1 ⟨6,3⟩])=none ∧
    read (bargain seventh [a,last,paid 55 1 seventh])=none ∧
    read (bargain seventh [paid 53 70 ⟨3,1⟩])=none ∧
    read {bargain seventh with facts:={(bargain seventh).facts with completeThrough:=⟨6,3⟩}}=none ∧
    read {bargain seventh with contract:={(bargain seventh).contract with considerationDue:=none}}=none ∧
    read {bargain seventh with contract:={(bargain seventh).contract with statute:=some (41,none)}}=none := by
  repeat' first | apply And.intro | rfl

def act (both : Bool) (key := 7) :=
  let b := bargain sixth [a,last] (.separateAct 22)
  {b with facts:={b.facts with declarations:=b.facts.declarations ++
    ([⟨11,1,22,.convey 7,3,6,⟨4,0⟩⟩] : List (Declaration Key Person)) ++
    (if both then ([⟨11,1,22,.convey key,6,3,⟨6,0⟩⟩] : List (Declaration Key Person)) else [])}}

theorem twoDocuments :
    read (act true)=none ∧
    Trials.result (act true) 6=some [0,100,41] ∧
    Trials.result (act false) 7=some [100,0,0] ∧
    Trials.result (act true 8) 7=some [100,0,0] ∧
    Trials.result (bargain sixth [a,last] (.underContract .onAvailability)) 4=some [0,100,70] := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Bargains.PriceTime.Tests
