import Dogma.RecallDuty
import Dogma.DocumentPortionTests



set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8500000
namespace Dogma.Personal.DocumentPortion.Recall.Tests
open Transfer Transfer.SuretyOutcome
open Papers.Listing (Sheet Viewpoint Status)
open OriginalReceipt (Duty)


def wire (uid k who n : Nat) (t : Moment) : MoneyEvent :=
  ⟨uid,11,t,⟨k,who,1,.money 1,n⟩⟩
def terms : Replacement.Attributes := ⟨⟨1,0⟩,some 10,some 9⟩
def coverFor (k face cap : Nat) : Cover :=
  ⟨{bank with totalPaymentLimit := some cap},loan k face,terms,.yes,.yes,.literal,[]⟩
def jointAt (e : MoneyEvent) (ds : List MoneyEvent) (t : Moment) : Joint :=
  ⟨⟨0,0⟩,ds,e,t,.yes,.yes⟩
def side (k face : Nat) (ds : List MoneyEvent) (i : Option Instrument := none) : Side :=
  ⟨loan k face,terms,⟨0,0⟩,ds,i⟩
def debit (n : Nat) := wire 91 7 0 n ⟨1,1⟩
def former (k n : Nat) := wire 61 k 2 n ⟨1,2⟩
def gross (n : Nat) := wire 5 7 2 n ⟨3,0⟩
def cut : Moment := ⟨4,0⟩
def p (k face id : Nat) : Sheet := ⟨id,1,loan k face,.main⟩
def give (k uid ref : Nat) (t : Moment) (ps : List Sheet) (toP := 2) : Act :=
  ⟨k,⟨uid,11,t,⟨1,toP,100,ref,ps⟩⟩⟩
def acts (es : List Act) : Acts := ⟨es,.yes⟩
def old33 : Input :=
  ⟨coverFor 7 33 68,jointAt (former 7 33) [] cut,some (side 8 35 []),[],.yes⟩
def prior33 : List Tender := [⟨100,old33.a.actual⟩]
def historic : Book := [⟨100,old33.a.actual,33⟩]
def spentDebt : Input :=
  {old33 with a := jointAt (gross 1) [] cut,prior := prior33}
def next35 : Input :=
  ⟨coverFor 8 35 68,jointAt (wire 5 8 2 35 ⟨3,0⟩) [] cut,some (side 7 33 []),prior33,.yes⟩
def sheetA := p 7 33 14
def sheetB := p 8 35 15
def fA : Papers.Listing.File := ⟨[sheetA],.yes⟩
def fB : Papers.Listing.File := ⟨[sheetB],.yes⟩
def forA := give 7 81 61 cut [sheetA]
def oldWrit : Duty := ⟨1,2,loan 7 33,100,61,⟨1,2⟩,33,.quotation⟩

def old (x : Input) (es : List Act) (id := 61) (ls := fA) :=
  (past x id .quotation ls (acts es) .retained).map fun r =>
    (r.report.duty,r.report.papers)

def both (x : Input) (es : List Act) (mode : Later) :=
  joint x 61 .quotation fA fB (acts es) .retained mode

def openA := some (some oldWrit,Status.remaining [sheetA])
def doneA := some (some oldWrit,Status.remaining [])

theorem noSecondTitle :
    book spentDebt = some historic ∧ transfer spentDebt = none ∧
    old spentDebt [] = openA ∧ old spentDebt [forA] = doneA ∧
    (both spentDebt [] .offered).2 = .proposal (gross 1) ∧
    (both spentDebt [] .paid).2 = .reported (gross 1) none ∧
    (both spentDebt [] .paid).1 = (both spentDebt [] .offered).1 ∧
    old spentDebt [] 5 = none ∧ old spentDebt [] 62 = none := by
  repeat' first | apply And.intro | rfl

def statusB (es : List Act) :=
  match (both next35 es .paid).2 with
  | .reported _ (some r) => some (r.report.duty.map Duty.amount,r.report.papers)
  | _ => none

def forB := give 8 82 5 ⟨3,2⟩ [sheetB]
theorem bothDebts :
    old next35 [] = openA ∧ old next35 [forA] = doneA ∧
    old next35 [forB] = openA ∧ old next35 [forB,forA] = doneA ∧
    statusB [] = some (some 35,.remaining [sheetB]) ∧
    statusB [forA] = statusB [] ∧ statusB [forB] = some (some 35,.remaining []) ∧
    statusB [forB,forA] = statusB [forB] := by
  repeat' first | apply And.intro | rfl

theorem matching :
    old next35 [give 8 81 61 cut [sheetA]] = openA ∧
    old next35 [give 7 81 61 cut [sheetA] 3] = openA ∧
    old next35 [give 7 81 5 cut [sheetA]] = openA ∧
    old next35 [give 7 81 61 ⟨1,1⟩ [sheetA]] = openA ∧
    old next35 [give 7 81 61 ⟨1,2⟩ [sheetA]] = openA ∧
    old next35 [give 7 81 61 ⟨1,3⟩ [sheetA]] = doneA ∧
    old next35 [give 7 5 61 cut [sheetA]] = some (some oldWrit,.openFacts) ∧
    old next35 [] 61 fB = some (some oldWrit,.openFacts) := by
  repeat' first | apply And.intro | rfl

theorem cutoffs :
    old (asOf next35 ⟨1,1⟩) [] = none ∧
    old (asOf next35 ⟨1,2⟩) [forA] = openA ∧
    (both (asOf next35 ⟨1,2⟩) [forA] .paid).2 = .notYet ∧
    old (asOf next35 ⟨3,9⟩) [forA] = openA ∧
    old (asOf next35 ⟨4,0⟩) [forA] = doneA := by
  repeat' first | apply And.intro | rfl

def splitA (n := 12) : Input :=
  ⟨coverFor 7 50 40,jointAt (gross 41) [debit n] cut,some (side 8 50 []),
    [⟨100,former 7 5⟩],.yes⟩
def leaf := p 7 50 10
def sheets : File := ⟨[leaf],.yes⟩
def issued := give 7 77 61 ⟨3,1⟩ [leaf]
def projection (x : Input) (es : List Act) :=
  let z := joint x 61 .quotation sheets sheets (acts es) .retained .paid
  let small := fun r : Answer => (r.report.payment.attributed,r.report.papers)
  (z.1.map small,match z.2 with
  | .reported _ v => v.map small
  | _ => none)

def between : Input :=
  {splitA with a := jointAt (gross 41) [debit 12,wire 98 7 0 10 ⟨2,0⟩] cut}
def extra : Input :=
  {splitA with prior := [⟨100,former 7 5⟩,⟨100,wire 64 7 2 3 ⟨2,1⟩⟩]}
def another (k : Key) := (past extra k .quotation sheets (acts []) .retained).map
  fun r => (r.report.payment.attributed,r.previous.length)

theorem separateTimes :
    projection splitA [] = (some (5,.remaining [leaf]),some (33,.remaining [leaf])) ∧
    projection splitA [issued] = (some (5,.remaining []),some (33,.remaining [leaf])) ∧
    projection between [issued] = (some (5,.remaining []),some (23,.remaining [leaf])) ∧
    another 61 = some (5,0) ∧ another 64 = some (3,1) ∧
    projection extra [] = (some (5,.remaining [leaf]),some (30,.remaining [leaf])) := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.DocumentPortion.Recall.Tests
