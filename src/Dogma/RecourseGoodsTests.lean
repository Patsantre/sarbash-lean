import Dogma.RecourseGoodsAccount



set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

namespace Dogma.Plural.RecourseGoods.Tests
open External.Schedule (watch)
open External.Schedule.Expense (Request duty)
open ShareBack.Contract (Acceptance Deed)

def grain := Object.thing 81
def priceUnit := Object.money 1
def reference : Standard := ⟨44,78,1⟩
def equivalent := Reading.value reference
def closed : Moment := ⟨10,4⟩
def endAt : Moment := ⟨10,9⟩

def receipt (id pos giver who n : Nat) (o := grain) : Active.Wire :=
  ⟨id,17,⟨10,pos⟩,⟨7,giver,who,o,n⟩⟩
def five := receipt 31 2 10 20 5
def seven := receipt 32 4 10 21 7
def two := receipt 31 2 10 20 2
def three := receipt 32 4 10 21 3

def file (o : Object) (n : Nat) (peers : List Person) : File :=
  ⟨⟨⟨10,peers⟩,⟨20,[21]⟩,.another⟩,7,17,9,.agreement,o,n⟩

def build (f : File) (ws : List Active.Wire) (limits : Option Table := none)
    (indivisible := false) (joint := true) (scale := 1) : Review :=
  let debt : Active.Debt :=
    {file := f, payers := {agreed := joint,indivisible := indivisible},
     holders := {agreed := limits.isNone}}
  let c : External.Case :=
    {atDebt := {debt := debt,due := ⟨10,1⟩}, scale := scale,
     owners := limits.map (fun xs => ⟨7,17,.holders,xs,.law,true⟩)}
  let r : Request :=
    ⟨{c := c,asOf := closed,cash := ws,complete := .yes},10,20,.yes,.yes,[],[]⟩
  ⟨r,endAt,.yes,some ⟨f,closed,reference,10,.yes⟩⟩

def lot := file grain 12 [11,12]
def parts : Option Table := some [(20,5),(21,7)]
def small : Option Table := some [(20,2),(21,3)]
def goods := build lot [five,seven] parts
def common := build lot [five,seven]
def pair := build (file grain 12 [11]) [five,seven] parts
def cash := build (file priceUnit 12 [11,12])
  [receipt 31 2 10 20 5 priceUnit,receipt 32 4 10 21 7 priceUnit] parts

theorem possible : Grounds goods ∧ Applies goods .inKind ⟨grain,1⟩ ∧
    Applies goods equivalent ⟨priceUnit,10⟩ ∧ (∃ z, External.Schedule.World goods.r.x z) := by
  have h : Grounds goods := (eligible_iff _).mp rfl
  exact ⟨h,(select_iff ..).mp rfl,(select_iff ..).mp rfl,(externalFacts h).1⟩

theorem actualGoods :
    (duty goods.r).object = grain ∧
    External.wires goods.r.x = [five,seven] ∧
    External.ticks goods.r.x.c 10 20 = some 5 ∧ External.ticks goods.r.x.c 10 21 = some 7 ∧
    watch goods.r.x 11 20 (External.Portion.payer 10) = some 5 ∧
    watch goods.r.x 12 21 (External.Portion.payer 10) = some 7 ∧
    Payout.ledger goods.r = some ⟨12,12,0,0⟩ ∧
    External.Schedule.balance goods.r.x 11 20 = some 0 ∧ External.Schedule.balance goods.r.x 12 21 = some 0 ∧
    Payout.award goods.r = none ∧ Payout.claim goods.r 11 = none ∧
    Payout.claim cash.r 11 = some ⟨12,3⟩ ∧ Payout.claim cash.r 12 = some ⟨12,3⟩ ∧
    portion cash 11 = none := by
  repeat' first | apply And.intro | rfl

theorem alternative :
    portion goods 11 = some ⟨12,3⟩ ∧ portion goods 12 = some ⟨12,3⟩ ∧
    defaultPart (duty goods.r) .payers 10 = some ⟨12,3⟩ ∧
    (External.Schedule.Expense.together goods.r).integer = some 8 ∧
    claim goods .undetermined 11 = none ∧
    demand goods .inKind 11 = some ⟨10,11,.doAct,grain,4⟩ ∧
    demand goods .inKind 12 = some ⟨10,12,.doAct,grain,4⟩ ∧
    demand goods equivalent 11 = some ⟨10,11,.doAct,priceUnit,40⟩ ∧
    demand goods equivalent 12 = some ⟨10,12,.doAct,priceUnit,40⟩ ∧
    claim goods .inKind 10 = none ∧ claim goods equivalent 20 = none ∧
    claim goods .inKind 21 = none ∧ claim goods equivalent 98 = none ∧
    demand pair .inKind 11 = some ⟨10,11,.doAct,grain,6⟩ ∧
    demand pair equivalent 11 = some ⟨10,11,.doAct,priceUnit,60⟩ ∧
    claim pair .inKind 12 = none := by
  repeat' first | apply And.intro | rfl

def diverted := receipt 32 4 10 20 7
def wrong := build lot [five,diverted] parts
def split := build lot [five,receipt 32 4 11 21 7] parts
def over := build lot [five,receipt 32 4 10 21 9] parts
def raw (a : Review) (ws : List Active.Wire) :=
  {a with r := {a.r with x := {a.r.x with cash := ws}}}

theorem counter :
    Payout.ledger wrong.r = some ⟨12,5,0,7⟩ ∧ claim wrong .inKind 11 = none ∧
    Payout.rights goods.r = [20,21] ∧ Payout.rights common.r = [20] ∧
    demand common .inKind 12 = some ⟨10,12,.doAct,grain,4⟩ ∧
    demand (raw common [five,diverted]) .inKind 12 = demand common .inKind 12 ∧
    demand (raw common [receipt 30 4 10 20 12]) .inKind 11 = demand common .inKind 11 ∧
    Payout.ledger split.r = some ⟨5,5,7,0⟩ ∧ External.Schedule.balance split.r.x 11 21 = some 0 ∧
    portion split 12 = none ∧ portion {split with r := {split.r with payer := 11}} 12 = none ∧
    Payout.ledger over.r = some ⟨14,12,0,0⟩ ∧ demand over equivalent 11 = demand goods equivalent 11 ∧
    portion (raw goods [five,{seven with uid := 31}]) 11 = none ∧
    portion (raw goods [seven,five]) 11 = none ∧
    portion (raw goods [five,receipt 32 4 10 21 7 (.thing 82)]) 11 = none ∧
    portion (raw goods [five,receipt 32 4 10 21 7 priceUnit]) 11 = none ∧
    portion (raw goods [five,{seven with deal := 18}]) 11 = none ∧
    portion (raw goods [five,{seven with what := {seven.what with forKey := 8}}]) 11 = none ∧
    portion (raw goods [five,{seven with time := ⟨10,5⟩}]) 11 = none ∧
    portion (raw goods []) 11 = none := by
  repeat' first | apply And.intro | rfl

def short := build lot [two,three] parts
def fullFive := build (file grain 5 [11,12]) [two,three] small
def splitFive := build (file grain 5 [11]) [two,three] small
def miniCash := build (file priceUnit 5 [11,12])
  [receipt 31 2 10 20 2 priceUnit,receipt 32 4 10 21 3 priceUnit] small
def units := build lot [receipt 31 2 10 20 10,receipt 32 4 10 21 14] parts false true 2

theorem twoThree :
    Payout.ledger short.r = some ⟨5,5,0,7⟩ ∧
    External.Schedule.balance short.r.x 10 20 = some 3 ∧ External.Schedule.balance short.r.x 10 21 = some 4 ∧
    portion short 11 = none ∧ demand short equivalent 11 = none ∧
    Payout.ledger fullFive.r = some ⟨5,5,0,0⟩ ∧
    claim fullFive .inKind 11 = some (grain,⟨5,3⟩) ∧
    demand fullFive .inKind 11 = none ∧ claim fullFive equivalent 12 = some (priceUnit,⟨50,3⟩) ∧
    Payout.claim miniCash.r 11 = some ⟨5,3⟩ ∧
    claim splitFive .inKind 11 = some (grain,⟨5,2⟩) ∧
    demand splitFive equivalent 11 = some ⟨10,11,.doAct,priceUnit,25⟩ ∧
    Payout.ledger units.r = some ⟨24,24,0,0⟩ ∧
    demand units equivalent 11 = some ⟨10,11,.doAct,priceUnit,40⟩ := by
  repeat' first | apply And.intro | rfl


def fixed : Quote := ⟨lot,closed,reference,10,.yes⟩
def priced (q : Quote) := {goods with quote := some q}
def missing := {goods with quote := none}
def indiv := build lot [receipt 32 4 10 21 12] none true

theorem valuation :
    Payout.ledger indiv.r = some ⟨12,12,0,0⟩ ∧ portion indiv 11 = none ∧
    portion (build lot [five,seven] none false false) 11 = none ∧
    portion {goods with fungible := .unknown} 11 = none ∧
    portion {goods with r := {goods.r with full := .unknown}} 11 = none ∧
    portion {goods with r := {goods.r with expense := .no}} 11 = none ∧
    portion {goods with r := {goods.r with x := {goods.r.x with complete := .unknown}}} 11 = none ∧
    portion missing 11 = some ⟨12,3⟩ ∧ demand missing .inKind 11 = demand goods .inKind 11 ∧
    claim missing equivalent 11 = none ∧
    claim (priced {fixed with file := {lot with source := 8}}) equivalent 11 = none ∧
    claim (priced {fixed with file := {lot with object := .thing 82}}) equivalent 11 = none ∧
    claim (priced {fixed with atTime := ⟨10,3⟩}) equivalent 11 = none ∧
    claim goods (.value {reference with place := 45}) 11 = none ∧
    claim goods (.value {reference with index := 45}) 11 = none ∧
    claim goods (.value {reference with currency := 81}) 11 = none ∧
    claim (priced {fixed with confirmed := .conflict}) equivalent 11 = none ∧
    claim (priced {fixed with price := 0}) equivalent 11 = none ∧
    demand (priced {fixed with price := 1}) equivalent 11 = some ⟨10,11,.doAct,priceUnit,4⟩ ∧
    demand (priced {fixed with price := 7}) equivalent 11 = some ⟨10,11,.doAct,priceUnit,28⟩ := by
  repeat' first | apply And.intro | rfl

def refund (id pos p n : Nat) (o := grain) (toWhom := 10) : Passive.Step :=
  ⟨id,17,⟨10,pos⟩,⟨7,.paid p toWhom o n⟩⟩
def one := refund 51 5 11 1
def rest := refund 52 7 11 3
def other := refund 53 8 12 4
def repaying (xs : List Passive.Step) := later goods endAt xs
def started := repaying [one]
def complete := repaying [one,rest]
def cashBack := repaying [refund 51 5 11 40 priceUnit]
def notice : Passive.Step := ⟨51,17,⟨10,5⟩,⟨7,.demand 10 [11] 4⟩⟩

theorem internalPayment :
    account started .inKind 11 = some ⟨grain,⟨12,3⟩,⟨3,9,0⟩⟩ ∧
    demand started .inKind 11 = some ⟨10,11,.doAct,grain,3⟩ ∧
    demand started .inKind 12 = some ⟨10,12,.doAct,grain,4⟩ ∧
    demand {complete with cut := ⟨10,6⟩} .inKind 11 = demand started .inKind 11 ∧
    claim {complete with cut := ⟨10,7⟩} .inKind 11 = none ∧
    portion complete 11 = some ⟨12,3⟩ ∧
    account complete .inKind 11 = some ⟨grain,⟨12,3⟩,⟨12,0,0⟩⟩ ∧
    claim complete .inKind 11 = none ∧ select complete equivalent = none ∧
    demand complete .inKind 12 = some ⟨10,12,.doAct,grain,4⟩ ∧
    account (repaying [one,rest,other]) .inKind 12 = some ⟨grain,⟨12,3⟩,⟨12,0,0⟩⟩ ∧
    account (repaying [refund 51 5 11 5]) .inKind 11 = some ⟨grain,⟨12,3⟩,⟨12,0,3⟩⟩ ∧
    demand (repaying [notice]) .inKind 11 = demand goods .inKind 11 ∧
    account cashBack equivalent 11 = some ⟨priceUnit,⟨120,3⟩,⟨120,0,0⟩⟩ ∧
    claim cashBack equivalent 11 = none ∧ claim cashBack .inKind 11 = none ∧
    demand cashBack equivalent 12 = some ⟨10,12,.doAct,priceUnit,40⟩ ∧
    demand (repaying [refund 51 5 11 5 priceUnit,refund 52 7 11 7 priceUnit]) equivalent 11 =
      some ⟨10,11,.doAct,priceUnit,28⟩ ∧
    claim (later fullFive endAt [one]) .inKind 11 = some (grain,⟨2,3⟩) := by
  repeat' first | apply And.intro | rfl

theorem attacks :
    select (repaying [one,one]) .inKind = none ∧
    select (repaying [one,{rest with uid := 51}]) .inKind = none ∧
    select (repaying [one,{rest with time := one.time}]) .inKind = none ∧
    select (repaying [rest,one]) .inKind = none ∧
    select (repaying [refund 31 5 11 4]) .inKind = none ∧
    select (repaying [refund 51 4 11 4]) .inKind = none ∧
    select (repaying [refund 51 5 11 4 grain 12]) .inKind = none ∧
    select (repaying [refund 51 5 10 4]) .inKind = none ∧
    select (repaying [refund 51 5 20 4]) .inKind = none ∧
    select (repaying [refund 51 5 11 4 (.thing 82)]) .inKind = none ∧
    select (repaying [refund 51 5 11 4 (.money 2)]) equivalent = none ∧
    select (repaying [{one with deal := 19}]) .inKind = none ∧
    select (repaying [one,refund 52 7 11 30 priceUnit]) .inKind = none ∧
    select (repaying [one,refund 52 7 11 30 priceUnit]) equivalent = none ∧
    select (raw goods [five,seven,receipt 53 8 11 10 4]) .inKind = none ∧
    select (repaying [refund 53 8 10 4 grain 20]) .inKind = none := by
  repeat' first | apply And.intro | rfl

def deed : Deed := ⟨lot,10,⟨10,6⟩,.personal [(11,.give 90),(12,.work 43)]⟩
def revised := {deed with terms := .personal [(11,.give 91),(12,.work 43)]}
def changed := {deed with duty := {lot with object := .thing 82}}
def future := {deed with startAt := ⟨11,1⟩}
def sign (d : Deed) (ps : List Person := [10,11,12]) :=
  ps.map fun p => Acceptance.mk p ⟨10,2⟩ d
def signed (xs : List Acceptance) (a := goods) :=
  {a with r := {a.r with signatures := xs}}
def disputed := signed (sign deed ++ sign revised)
def different := signed (sign changed)
def incomplete := signed (sign deed [10,11] ++ sign revised [12])

theorem revisions :
    terms (signed (sign deed)) = .special deed ∧
    terms (signed (sign deed ++ sign deed)) = .special deed ∧
    terms (signed (sign deed [10,11] ++ sign deed [12])) = .special deed ∧
    terms incomplete = .general ∧ claim incomplete .inKind 11 = claim goods .inKind 11 ∧
    terms (signed (sign deed [10,11,20])) = .general ∧
    terms (signed (sign {deed with payer := 11})) = .general ∧
    terms (signed (sign {deed with startAt := ⟨10,3⟩})) =
      .special {deed with startAt := ⟨10,3⟩} ∧
    terms (signed (sign future)) = .general ∧
    terms (later (signed (sign future)) ⟨11,1⟩ []) = .special future ∧
    terms (signed (sign deed [10,11] ++ [⟨12,⟨10,7⟩,deed⟩])) = .general ∧
    select (signed (sign deed)) .inKind = none ∧
    select (signed (sign deed) started) equivalent = none ∧
    select (signed (sign deed) started) .inKind = none ∧
    terms disputed = .conflict ∧ terms (signed (sign revised ++ sign deed)) = .conflict ∧
    terms different = .conflict ∧ portion different 11 = none ∧
    Payout.ledger disputed.r = Payout.ledger goods.r ∧
    claim disputed .inKind 11 = none ∧ claim disputed equivalent 12 = none := by
  repeat' first | apply And.intro | rfl



def loan : Request :=
  let f : File := ⟨⟨⟨10,[11,12]⟩,⟨20,[]⟩,.borrowing⟩,7,17,9,.agreement,priceUnit,1000+200⟩
  (build f [receipt 31 4 10 20 1200 priceUnit]).r

theorem compareLoan :
    (Payout.burden loan 10).bind Ratio.integer = some 400 ∧
    (Payout.claim loan 11).bind Ratio.integer = some 400 ∧
    (Payout.claim loan 12).bind Ratio.integer = some 400 ∧
    Payout.claim loan 10 = none ∧
    (Payout.cash loan).bind (fun t => t.together.integer) = some 800 ∧
    portion {goods with r := loan} 11 = none := by
  repeat' first | apply And.intro | rfl



theorem repeatedRequest :
    demand (via goods 21) .inKind 11 = some ⟨10,11,.doAct,grain,4⟩ ∧
    account (via complete 21) .inKind 11 = account complete .inKind 11 ∧
    claim (via complete 21) equivalent 11 = none ∧
    claim (via (later complete ⟨11,1⟩ [{other with time := ⟨11,1⟩}]) 21) .inKind 11 = none ∧
    portion (via goods 22) 11 = none ∧
    select {goods with cut := ⟨10,3⟩} .inKind = none ∧
    claim (repaying [refund 51 5 11 4 priceUnit]) equivalent 11 = some (priceUnit,⟨108,3⟩) ∧
    claim (repaying [refund 51 5 11 4 priceUnit]) .inKind 11 = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Plural.RecourseGoods.Tests
