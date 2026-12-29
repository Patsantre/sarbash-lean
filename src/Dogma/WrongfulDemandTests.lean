import Dogma.WrongfulDemandBoundary
import Dogma.TenderReviewTests

set_option autoImplicit false

namespace Dogma.Cession.WrongfulDemand.Tests
open Redress
open Mail.Trials (changeOf inbox letter)
open OwnDelivery.Tender.Later (together)
open OwnDelivery.Tender.Later.Examples (book event pay failAt right move laterMove
  cash notice harm compensation debt costs answer)

def pre : Moment := ⟨8,1⟩
def post : Moment := ⟨8,2⟩
def payment (id amount : Nat) (u := post) (recipient := 6) : Item Mail.Action :=
  {pay 8 amount id recipient with time := u}


def refused := book (event ⟨4,4⟩ 6) [pay 3,payment 74 6]
def noBlock : OwnDelivery.File :=
  {refused with event := {refused.event with response := .ignored}}

def state (left taken : Nat) (lost := 0) : Mail.State :=
  {first := 3, current := {right with b := debt left}, history := [move],
   toHolder := taken, ineffective := lost}


def demand : Item Dogma.Demand := ⟨73,17,failAt,⟨6,2,.doAct,cash,10⟩⟩
def signed : Statement := ⟨6,17,31,⟨4,4⟩,4⟩
def base : File := ⟨movement noBlock,move,31,demand,some signed,.yes⟩
def charge : Cost := ⟨demand,right.b,signed,harm,0,⟨6,2⟩,.yes,.no⟩
def full : Answer := ⟨state 6 4,state 0 10,some 4,some compensation⟩
def beforeLast : Answer := {full with nowState := state 6 4}
def checkAt (f : File) (x := charge) (t := post) := evaluate f t (some x)

theorem changeOfConduct :
    movement refused = movement noBlock ∧
    together refused pre (OwnDelivery.Tender.Later.Examples.evidence 6) costs = some (answer 6,state 6 4) ∧
    together refused post (OwnDelivery.Tender.Later.Examples.evidence 6) costs = some (answer 6,state 0 10) ∧
    (∀ s, ¬ DefaultTime.Mora (OwnDelivery.scene noBlock s)) ∧
    (∀ raw v, together noBlock post raw v = none) ∧
    checkAt base charge pre = some beforeLast ∧ checkAt base = some full ∧
    OwnDelivery.principal noBlock = some (debt 6) ∧
    Mail.review noBlock.initial noBlock.box post noBlock.trail = some (state 0 10) := by
  have out : (∀ e, noBlock.event.response ≠ .refusal e true) ∧
      (∀ k, noBlock.event.response ≠ .omission k true) := by simp [noBlock]
  refine ⟨rfl,rfl,rfl,fun s => (noMora noBlock s out).1,
    fun raw v => oldLimit noBlock post raw v out,rfl,rfl,?_⟩
  · exact sameDebt (f := base) (t := post) (cost := some charge) (a := full) rfl noBlock rfl rfl

theorem attainable :
    Allowed base post (some charge) full ∧
    (∃ x, Slices base.ledger failAt post (state 6 4) (state 0 10) ∧
      Wrong base post (state 6 4) 4 ∧ some charge = some x ∧
      Caused base post (state 6 4) x compensation) ∧
    Defence.lodged .informed base.ledger.initial base.ledger.box base.ledger.trail
      (plea base full) 6 failAt post = some true := by
  have h : evaluate base post (some charge) = some full := rfl
  obtain ⟨s,w,x,e,c⟩ := (award_iff base post (some charge)
    (state 6 4) (state 0 10) 4 compensation).mp h
  exact ⟨(evaluate_iff ..).mp h,⟨x,s,w,e,c⟩,personal h (n := 4) rfl⟩

def withDemand (q : Dogma.Demand) : File :=
  {base with request := {demand with what := q}}
def elsewhere := withDemand {demand.what with against := 9}
def fromOld := withDemand {demand.what with byWhom := 3}
def noWrong : Answer := {full with repeated := none, damages := none}
def noSum : Answer := {full with damages := none}


theorem oneDetail :
    base.ledger = elsewhere.ledger ∧ base.request.time = elsewhere.request.time ∧
    evaluate base post none = some noSum ∧ evaluate elsewhere post none = some noWrong ∧
    checkAt elsewhere = some noWrong ∧ checkAt fromOld = some noWrong ∧
    checkAt (withDemand {demand.what with quantity := 6}) = some noWrong ∧
    checkAt (withDemand {demand.what with quantity := 11}) = some noWrong ∧
    checkAt (withDemand {demand.what with object := .money 2}) = some noWrong ∧
    checkAt {base with key := 32} = some noWrong ∧
    checkAt {base with request := {demand with deal := 18}} = some noWrong := by
  repeat' first | apply And.intro | rfl


theorem knowledge :
    checkAt {base with note := none} = some noWrong ∧
    checkAt {base with note := some {signed with credited := 5}} = some noWrong ∧
    checkAt {base with note := some {signed with signer := 3}} = some noWrong ∧
    checkAt {base with note := some {signed with signed := ⟨4,2⟩}} = some noWrong ∧
    checkAt {base with note := some {signed with signed := failAt}} = some noWrong ∧
    checkAt {base with term := .unknown} = some noWrong ∧
    checkAt {base with term := .conflict} = some noWrong ∧
    checkAt {base with term := .no} = some noWrong := by
  repeat' first | apply And.intro | rfl

def byLetter (m : Mail.Letter) : File :=
  {base with ledger := {base.ledger with box := inbox [m]}}

theorem strictNotice :
    checkAt (byLetter {notice with reached := some ⟨4,4⟩}) = some full ∧
    checkAt (byLetter {notice with reached := some failAt}) = some noWrong ∧
    checkAt (byLetter {notice with reached := some ⟨4,6⟩}) = some noWrong ∧
    checkAt (byLetter {notice with reached := none}) = some noWrong ∧
    checkAt (byLetter {notice with addressed := 9}) = some noWrong ∧
    checkAt (byLetter {notice with names := 7}) = some noWrong ∧
    checkAt (byLetter {notice with sent := ⟨3,1⟩}) = none ∧
    checkAt base charge ⟨4,4⟩ = none ∧
    checkAt base charge failAt = some {beforeLast with damages := none} := by
  repeat' first | apply And.intro | rfl

def byLoss (x : Loss) := checkAt base {charge with gross := x}

theorem causal :
    checkAt base {charge with without := 4} =
      some {full with damages := some {compensation with units := 3}} ∧
    checkAt base {charge with without := 7} = some noSum ∧
    checkAt base {charge with without := 8} = some noSum ∧
    checkAt base {charge with replyTo := {demand with uid := 90}} = some noSum ∧
    checkAt base {charge with replyTo := {demand with time := ⟨4,4⟩}} = some noSum ∧
    checkAt base {charge with original := {right.b with units := 11}} = some noSum ∧
    checkAt base {charge with account := {signed with credited := 5}} = some noSum ∧
    checkAt base {charge with necessary := .unknown} = some noSum ∧
    checkAt base {charge with excuse := .yes} = some noSum ∧
    checkAt base {charge with excuse := .unknown} = some noSum ∧
    checkAt base {charge with valued := ⟨4,5⟩} = some noSum ∧
    checkAt base {charge with valued := ⟨8,3⟩} = some noSum ∧
    byLoss {harm with linked := false} = some noSum ∧
    byLoss {harm with atTime := failAt} = some noSum ∧
    byLoss {harm with atTime := ⟨4,4⟩} = some noSum ∧
    byLoss {harm with victim := 9} = some noSum ∧
    byLoss {harm with responsibleFor := 7} = some noSum ∧
    byLoss {harm with obligation := 32} = some noSum ∧
    byLoss {harm with deal := 18} = some noSum ∧
    byLoss {harm with id := 31} = some noSum ∧
    byLoss {harm with units := 0} = some noSum := by
  repeat' first | apply And.intro | rfl

def tailAt (e : Item Mail.Action) : File :=
  {base with ledger := {base.ledger with trail := [changeOf move 10,pay 3,e]}}


theorem journal :
    checkAt (tailAt (payment 72 6)) charge pre = some beforeLast ∧
    checkAt (tailAt (payment 72 6)) = none ∧
    checkAt (tailAt (payment 73 6)) charge pre = some beforeLast ∧
    checkAt (tailAt (payment 73 6)) = some noWrong ∧
    checkAt (tailAt (payment 74 6 failAt)) = some {noWrong with thenState := state 0 10} ∧
    checkAt (tailAt (payment 74 6 ⟨4,3⟩)) = none ∧
    checkAt (tailAt (payment 74 2)) = some {full with nowState := state 4 6} ∧
    checkAt (tailAt (payment 74 7)) = some {full with nowState := state 0 10 1} ∧
    checkAt (tailAt (payment 74 6 post 3)) = some {full with nowState := state 6 4 6} := by
  repeat' first | apply And.intro | rfl



def caseOf (face first last : Nat) (recipient := 6) : File :=
  {base with
    ledger := ⟨{right with b := {right.b with units := face}},base.ledger.box,
      [changeOf move face,pay 3 first 72 recipient,payment 74 last]⟩
    note := some {signed with credited := first}
    request := {demand with what := {demand.what with quantity := face}}}

def smaller := caseOf 12 5 2
def three : Cost :=
  {charge with
    replyTo := smaller.request
    original := smaller.ledger.initial.b
    account := {signed with credited := 5}
    without := 4}
def result12 : Answer :=
  ⟨state 7 5,state 5 7,some 5,some {compensation with units := 3}⟩

theorem forecast :
    checkAt smaller three pre = some {result12 with nowState := state 7 5} ∧
    checkAt smaller three = some result12 ∧
    checkAt (caseOf 12 5 7) three = some {result12 with nowState := state 0 12} ∧
    checkAt (caseOf 12 12 1) three =
      some ⟨state 0 12,state 0 12 1,some 12,none⟩ ∧
    checkAt (caseOf 12 12 1) {three with account := {signed with credited := 12}} =
      some ⟨state 0 12,state 0 12 1,some 12,result12.damages⟩ ∧
    checkAt (caseOf 12 5 2 3) three =
      some ⟨state 12 0 5,state 10 2 5,none,none⟩ := by
  repeat' first | apply And.intro | rfl



def beforeNotice : File :=
  let f := caseOf 12 5 2 3
  {f with ledger := {f.ledger with box := inbox [{notice with reached := some ⟨4,4⟩}]}}

theorem formerPayee :
    (caseOf 12 5 2 3).ledger.trail = beforeNotice.ledger.trail ∧
    checkAt beforeNotice three = some {result12 with
      thenState := {state 7 0 with toOthers := 5}
      nowState := {state 5 2 with toOthers := 5}} := by
  exact ⟨rfl,rfl⟩


def secondLetter := letter laterMove 6 5 2
def two : Ledger :=
  ⟨right,inbox [notice,secondLetter],[changeOf move 10,pay 3,changeOf laterMove 6]⟩
def firstClaim : File := {base with ledger := two}
def secondClaim : File :=
  {firstClaim with
    move := laterMove
    request := ⟨75,17,⟨5,4⟩,{demand.what with byWhom := 7}⟩
    note := some {signed with signer := 7,signed := ⟨5,3⟩}}
def secondCost : Cost :=
  {charge with
    replyTo := secondClaim.request
    account := {signed with signer := 7,signed := ⟨5,3⟩}
    gross := {harm with id := 92,atTime := ⟨5,5⟩,responsibleFor := 7}}
def moved : Mail.State :=
  {state 6 4 with
   current := {right with b := {debt 6 with creditor := 7}}
   history := [move,laterMove]}
def firstResult : Answer := {full with nowState := moved}
def secondResult : Answer :=
  ⟨moved,moved,some 4,some {compensation with debtor := 7,key := 92}⟩

theorem successive :
    firstClaim.ledger = secondClaim.ledger ∧
    checkAt firstClaim = some firstResult ∧
    checkAt secondClaim secondCost = some secondResult ∧
    checkAt firstClaim secondCost = some {firstResult with damages := none} ∧
    checkAt firstClaim {charge with gross := {harm with responsibleFor := 7}} =
      some {firstResult with damages := none} ∧
    checkAt {firstClaim with ledger := {two with box := inbox [notice,{secondLetter with sent := ⟨5,3⟩}]}} = none := by
  repeat' first | apply And.intro | rfl



theorem notFromMovement :
    ¬ ∃ predict : Ledger → Mail.State → Person,
      ∀ f x a b, checkAt f x = some a → a.damages = some b →
        predict f.ledger a.nowState = b.debtor := by
  rintro ⟨predict,rule⟩
  have old : predict two moved = 6 :=
    rule firstClaim charge firstResult compensation successive.2.1 rfl
  have new : predict two moved = 7 :=
    rule secondClaim secondCost secondResult {compensation with debtor := 7,key := 92}
      successive.2.2.1 rfl
  cases old.symm.trans new



def ask75 : Item Dogma.Demand := {demand with what := {demand.what with quantity := 75}}
def swap (a b : Nat) : File := {caseOf 100 a b with request := ask75}
def cost75 :=
  {charge with
    replyTo := ask75
    original := {right.b with units := 100}
    account := {signed with credited := 30}}

theorem swapAmounts :
    checkAt (swap 20 30) {cost75 with account := {signed with credited := 20}} = some ⟨state 80 20,state 50 50,none,none⟩ ∧
    checkAt (swap 30 20) cost75 =
      some ⟨state 70 30,state 50 50,some 5,some compensation⟩ := by
  exact ⟨rfl,rfl⟩

theorem notFromBalance :
    ¬ ∃ predict : Mail.State → Item Dogma.Demand → Option Nat,
      ∀ f a, evaluate f post none = some a → predict a.nowState f.request = a.repeated := by
  rintro ⟨predict,rule⟩
  have one : predict (state 50 50) ask75 = none :=
    rule (swap 20 30) ⟨state 80 20,state 50 50,none,none⟩ rfl
  have twoCases : predict (state 50 50) ask75 = some 5 :=
    rule (swap 30 20) ⟨state 70 30,state 50 50,some 5,none⟩ rfl
  cases one.symm.trans twoCases

end Dogma.Cession.WrongfulDemand.Tests
