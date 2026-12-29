import Dogma.RecoverCostReturn
import Dogma.WritRequestsTests
import Dogma.ReplyTitleTests
import Dogma.SecondaryBatchNetTests

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
namespace Dogma.Secondary.RecoverCost.Tests
open Triangle Correspondence
open Triangle.Tests (money cash paidMain full sure)
open Correspondence.Settlement.Writ (Step)
open Correspondence.Settlement.Writ.Requests.Tests (forty transfer at11 bill)
open Triangle.Notice.Tests (without)
open Triangle.Opposition.Tests (old)

def file (p : Payment) : File := ⟨.primary,.receipt,p,[]⟩



def delayed (n : Nat) : Payment :=
  let f := full.x.file
  let slow : Answer := ⟨103,17,⟨4,3⟩,⟨3,2,1,0,some ⟨6,6⟩⟩⟩
  {full with actual:=money n,x:={full.x with file:={f with history:=⟨Trials.call,some slow⟩}}}

def before (k n : Nat) := {delayed n with before:=[paidMain k]}
def fromBook (k : Nat) := file (before k 45)

theorem changedPrior :
    delayed 40 = forty ∧
    Settlement.balance .primary .receipt (before 63 45) [] 100 = some ⟨100,0,63,45,37,0,8⟩ ∧
    Settlement.effect .primary .receipt (before 63 45) [] =
      some (.recourse (title (before 63 45) 37)) ∧
    Settlement.balance .primary .receipt (before 64 45) [] 100 = some ⟨100,0,64,45,36,0,9⟩ ∧
    Settlement.effect .primary .receipt (before 64 45) [] =
      some (.recourse (title (before 64 45) 36)) ∧
    (first (fromBook 63) {}).map (fun q => (q.cost.uncovered,face q,q.cost.excess)) =
      some (45,37,8) ∧
    (first (fromBook 64) {}).map (fun q => (q.cost.uncovered,face q,q.cost.excess)) =
      some (45,36,9) ∧
    first {fromBook 64 with clock:=.dispatch} {} = none := by
  repeat' first | apply And.intro | rfl

def ask (p : Payment) (n id pos : Nat) : Step :=
  ⟨id,17,at11 pos,.ask (title p n)⟩
def pay (p : Payment) (limit n id pos : Nat) := transfer p (title p limit) n id pos

def request40 := ask forty 40 81 1
def give (n : Nat) := pay forty 40 n 82 2
def object (n k : Nat) :=
  Settlement.Writ.oppose .primary .receipt .ordinary .paid forty [] without [request40,give n]
    (bill forty k 83 3) .yes old

def returned (xs : List Step) :=
  (single (file forty) {} xs (at11 9) .yes).map fun r =>
    (face r.basis,r.sent,r.account.credited,r.account.openAmount,r.account.extra,r.basis.cost.held)


theorem changedBack :
    object 15 25 = some (25,.yes) ∧ object 16 25 = none ∧ object 16 24 = some (24,.yes) ∧
    returned [request40,ask forty 40 83 3] = some (40,0,0,40,0,60) ∧
    returned [request40,give 15,ask forty 25 83 3] = some (40,15,15,25,0,60) ∧
    returned [request40,give 16,ask forty 25 83 3] = none ∧
    returned [request40,give 16,ask forty 24 83 3] = some (40,16,16,24,0,60) ∧
    returned [request40,give 16,pay forty 40 24 84 4] = some (40,40,40,0,0,60) ∧
    returned [request40,give 16,pay forty 40 25 84 4] = some (40,41,40,0,1,60) ∧
    returned [request40,give 16,give 16] = none := by
  repeat' first | apply And.intro | rfl

def quiet (t : Terms) :=
  (first (file forty) t).map fun q => (q.initial,q.cost.saved,q.cost.uncovered,q.recourse)

def intent (b : Bool) : Terms := {gift:=some ⟨3,2,7,true,b⟩}

theorem compensation :
    quiet (intent false) = some (.recourse (title forty 40),40,40,some (title forty 40)) ∧
    quiet (intent true) = some (.recourse (title forty 40),40,40,none) ∧
    quiet {counter:=12} = some (.recourse (title forty 40),28,28,some (title forty 28)) ∧
    quiet {counter:=40} = some (.recourse (title forty 40),0,0,none) ∧
    quiet {counter:=41} = none ∧ quiet {refund:=1} = none ∧
    quiet {gift:=some ⟨4,2,7,true,true⟩} = none ∧
    quiet {intent true with counter:=1} = none ∧
    single (file forty) (intent true) [give 15] (at11 9) .yes = none ∧
    (first (file sure) {}).map (fun q => (q.initial,q.recourse,q.cost.saved)) =
      some (.security 100,none,100) ∧
    (first (file (before 100 45)) {}).map (fun q => (q.initial,q.recourse,q.cost.uncovered)) =
      some (.exhausted,none,45) := by
  repeat' first | apply And.intro | rfl

def secured := Settlement.Tests.portion 50
theorem retained :
    (Settlement.convey Settlement.Tests.limit .primary .receipt secured []).map
        (fun z => (z.held,z.successor.units,z.successor.creditor)) = some (60,40,3) ∧
    (first (file secured) {}).map (fun q => (q.cost.held,q.cost.applied,q.cost.excess,q.recourse)) =
      some (60,40,10,none) := by
  exact ⟨rfl,rfl⟩



def five := file (before 95 2)
def more (n : Nat) := cash 43 3 n 9 6
def offsetOne : Terms := {counter:=1}
def left : Quote :=
  ⟨⟨100,0,95,2,2,3,0⟩,.recourse ⟨3,2,17,7,42,⟨9,5⟩,2⟩,⟨5,3,2,2,1,0⟩,
    some ⟨3,2,17,7,42,⟨9,5⟩,1⟩⟩
def last : Quote :=
  ⟨⟨3,0,0,1,1,2,0⟩,.recourse ⟨3,2,17,7,43,⟨9,6⟩,1⟩,⟨3,2,1,1,0,0⟩,
    some ⟨3,2,17,7,43,⟨9,6⟩,1⟩⟩
def x := pay five.p 1 1 82 2
def y := pay (next five (more 1)) 1 1 83 3
def trial (xs : List Step) := evaluate five (more 1) offsetOne {} xs (at11 9) .yes
def settled (q : Quote) : Row := ⟨q,1,⟨1,0,0⟩⟩
def still (q : Quote) : Row := ⟨q,0,⟨0,1,0⟩⟩
def finalCost := left.cost.join last.cost

theorem sequence :
    pair five (more 1) offsetOne {} = some (left,last) ∧
    trial [] = some (still left,still last) ∧
    trial [x] = some (settled left,still last) ∧
    trial [x,y] = some (settled left,settled last) ∧
    finalCost = ⟨5,2,3,3,1,0⟩ ∧ finalCost.Restored 2 ∧ ¬finalCost.Restored 1 := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl⟩,fun k => ?_⟩
  have h : 0 + 1 + 1 = (3 : Nat) := k.1
  contradiction

theorem realized :
    History five (more 1) offsetOne {} [x,y] (at11 9) .yes (settled left) (settled last) ∧
    (∀ a b, History five (more 1) offsetOne {} [x,y] (at11 9) .yes a b →
      a = settled left ∧ b = settled last) := by
  have run := sequence.2.2.2.1
  refine ⟨(history ..).mp run,fun a b h => ?_⟩
  exact Prod.mk.inj (Option.some.inj (((history ..).mpr h).symm.trans run))

def figures (m : Money) :=
  (pair five m offsetOne {}).map fun v =>
    (face v.1,face v.2,v.2.cost.held,v.2.flow.extra)

theorem boundaries :
    figures (more 0) = none ∧ figures (more 3) = some (1,3,0,0) ∧
    figures (more 4) = some (1,3,0,1) ∧
    figures (cash 42 3 1 9 6) = none ∧ figures (cash 43 3 1 9 5) = none ∧
    figures (cash 43 3 1 10 2) = none ∧ figures (cash 43 4 1 9 6) = none ∧
    figures (cash 103 3 1 9 6) = none ∧
    (pair (file (before 99 1)) (more 1) {} {}).map
      (fun k => (face k.1,face k.2,k.2.flow.extra,k.2.cost.held)) = some (1,0,1,0) ∧
    (pair five (more 1) {counter:=2} {}).map
      (fun k => (face k.1,face k.2,k.2.cost.held)) = some (0,1,2) := by
  repeat' first | apply And.intro | rfl

def badId (k giver recipient : Nat) : Step :=
  ⟨83,17,at11 3,.pay (title (next five (more 1)) 1) ⟨k,giver,recipient,.money 1,1⟩⟩

theorem labels :
    trial [x,badId 43 2 3] = some (settled left,settled last) ∧
    trial [x,badId 42 2 3] = none ∧ trial [x,badId 43 2 1] = none ∧
    trial [x,badId 43 3 2] = none ∧ trial [x,x] = none ∧ trial [y,x] = none ∧
    trial [x,{y with uid:=42}] = none ∧ trial [x,{y with uid:=43}] = none ∧
    trial [x,{y with uid:=103}] = none ∧ trial [x,{y with time:=at11 10}] = none ∧
    trial [x,{y with deal:=18}] = none ∧
    evaluate five (more 1) offsetOne {} [x,y] (at11 9) .unknown = none := by
  repeat' first | apply And.intro | rfl




def again := pay five.p 1 1 83 3
theorem wrongAllocation :
    trial [x,again] = some (⟨left,2,⟨1,0,1⟩⟩,still last) ∧
    finalCost.Restored (Settlement.Writ.repaid [x,again]) ∧
    ¬ Closed (still last) ∧ ¬ Closed ⟨left,2,⟨1,0,1⟩⟩ := by
  refine ⟨rfl,⟨rfl,rfl,rfl⟩,fun h => ?_,fun h => ?_⟩
  · have n : (1 : Nat) = 0 := h.1
    contradiction
  · have n : (1 : Nat) = 0 := h.2.1
    contradiction


def one := file (before 99 2)
def oneBack := pay one.p 1 1 82 2
def residue : Position := ⟨1,0,2,1,0,0⟩
def refundAt (n : Nat) :=
  (single one {refund:=n} [oneBack] (at11 9) .yes).map fun r =>
    (r.basis.cost,r.sent,r.account)

theorem smallest :
    refundAt 0 = some (residue,1,⟨1,0,0⟩) ∧
    residue.Traced ∧ residue.Principal 1 ∧ ¬residue.Payer 1 ∧ ¬residue.Creditor ∧
    refundAt 1 = some ({residue with refund:=1},1,⟨1,0,0⟩) ∧
    Position.Restored {residue with refund:=1} 1 ∧
    (∀ (p : Position) (n : Nat), p.Traced → 0 < p.applied →
      p.Principal n → ¬p.Payer n → 1 ≤ p.due ∧ 2 ≤ p.paid) := by
  refine ⟨rfl,⟨rfl,by decide,by decide⟩,rfl,?_,?_,rfl,⟨rfl,rfl,rfl⟩,?_⟩
  · change (1 : Nat) ≠ 2
    decide
  · change (2 : Nat) ≠ 1
    decide
  · intro p n h a l k
    unfold Position.Traced at h
    unfold Position.Principal at l
    unfold Position.Payer at k
    omega


def stale : Position := ⟨1,1,1,1,0,0⟩
theorem oneEquality :
    stale.Payer 1 ∧ ¬stale.Principal 1 ∧ ¬stale.Traced ∧
    (first (file (before 99 1)) {}).map (fun q => q.cost.held) = some 0 := by
  refine ⟨rfl,?_,?_,rfl⟩
  · change (2 : Nat) ≠ 1
    decide
  · exact fun h => (by decide : (2 : Nat) ≠ 1) h.1

open Triangle.Batch.Answer.Tests (response)
open Triangle.Batch.Tests (lot)

def ruling (exercised : Bool) :=
  let reply := if exercised then response full 100 else response full 100 none
  (Batch.Answer.decideBill .paid full without lot reply).map fun p =>
    (p.1.used,p.2.mayObject,p.2.challenged,p.2.net)

theorem separateDefence :
    ruling true = some (100,true,30,70) ∧ ruling false = some (100,true,0,100) ∧
    (single (file full) {} [] (at11 9) .yes).map
      (fun r => (face r.basis,r.sent,r.account.openAmount)) = some (100,0,100) := by
  exact ⟨rfl,rfl,rfl⟩



def limited := file {full with actual:=money 40,x:=Triangle.Tests.claim (Means.Instant.Test.item 0 Means.Instant.Test.noOther) 60}

theorem oneLimit :
    (pair limited (more 40) {} {}).map (fun v =>
      (v.1.flow.used,v.2.flow.used,v.2.flow.extra,v.2.cost.held,face v.2)) =
        some (40,20,20,40,20) := by rfl


def hundred : Quote :=
  ⟨⟨100,0,0,100,100,0,0⟩,.recourse (title full 100),⟨100,0,100,100,0,0⟩,
    some (title full 100)⟩

theorem insufficient :
    ¬ ∃ n, n ≤ 70 ∧ hundred.cost.Restored n := by
  have h : first (file full) {} = some hundred := rfl
  have bill : Batch.Answer.decideBill .paid full without lot (response full 100) =
      some (hundred.flow,⟨.recourse,3,2,42,100,true,30,70⟩) := rfl
  have k := (defence h rfl bill).2.2
  exact fun a => (by decide : (30 : Nat) ≠ 0) (k.mp a).2

theorem beforeCollection :
    finalCost.Restored (face left + face last) ∧ ¬finalCost.Restored 0 ∧
    finalCost.Restored (Settlement.Writ.repaid [x] + (still last).account.openAmount) ∧
    ¬finalCost.Restored (Settlement.Writ.repaid [x]) := by
  have run := sequence.2.1
  have eq := (valuation run rfl rfl).2.2
  refine ⟨sequence.2.2.2.2.2.1,fun k => ?_,sequence.2.2.2.2.2.1,sequence.2.2.2.2.2.2⟩
  exact (by decide : (2 : Nat) ≠ 0) (eq.mp k).2

end Dogma.Secondary.RecoverCost.Tests
