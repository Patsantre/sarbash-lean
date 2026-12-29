import Dogma.LossFindingBridge



set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000
namespace Dogma.Plural.LossFinding.Tests
open ShareBack ShareBack.Fraction ShareBack.Fraction.Insolvent
open Pair (wire)
open ShareBack.Trials (loan issue paid ending charge)
open Passive (Step)

def point : Moment := ⟨2,6⟩
def cut : Moment := ⟨2,8⟩
def bookAt (es : List Step) : Entry := ⟨loan,10,issue,paid ++ es,.yes,.ordinary⟩
def ask (es : List Step) : Request := ⟨bookAt es,12,point,cut⟩
def x395 := wire 5 12 10 395
def test := ask [x395]



def bank : Ledger :=
  ⟨⟨loan,10,issue,[wire 1 10 20 1000,wire 2 10 20 200,wire 5 12 10 395],.yes,.ordinary⟩,
    cut,⟨2,9⟩,.yes,.yes,.yes⟩
def finding : Notice :=
  ⟨⟨loan,10,issue,[wire 1 10 20 1000,wire 2 10 20 200,wire 5 12 10 395],.yes,.ordinary⟩,
    12,.recourse,point,⟨2,7⟩,.unpaid,.yes⟩
def sources : Sources := ⟨bank,some finding,⟨2,9⟩⟩
def withNotice (a : Notice) := {sources with notice := some a}
def finalProof := withNotice {finding with fact := .finalUnpaid}
def view (s : Sources) := claim .onDate test s 11
def sum805 : Ratio := ⟨805,2⟩

theorem actual : Grounds .onDate test sources ∧ Grounds .definitive test finalProof := by
  constructor <;> apply (ready_iff ..).mp <;> rfl

theorem example805 :
    returned test = 395 ∧ back test 11 = 0 ∧
    divide .onDate test sources = some ⟨⟨15,3⟩,⟨15,6⟩,sum805⟩ ∧
    burden .onDate test sources 10 = some sum805 ∧
    burden .onDate test sources 11 = some sum805 ∧
    burden .onDate test sources 12 = none ∧
    check .onDate test sources 11 = some ⟨⟨15,3⟩,sum805,⟨0,805,0⟩⟩ ∧
    view sources = some sum805 ∧ claim .onDate test sources 10 = none ∧
    claim .onDate test sources 12 = none ∧ claim .onDate test sources 20 = none ∧
    (unpaid test).integer = some 5 ∧ (increase test).integer = none ∧
    (increase test).total * 2 = 5 * (increase test).count := by
  repeat' first | apply And.intro | rfl

theorem twoReadings :
    view sources = some sum805 ∧ claim .definitive test sources 11 = none ∧
    view finalProof = some sum805 ∧ claim .definitive test finalProof 11 = some sum805 ∧
    claim .definitive test sources 11 ≠ some sum805 := by
  repeat' first | apply And.intro | rfl | decide

theorem oldGap :
    (ending [x395]).payable cut = none ∧
    Risk.claim test.origin ⟨12,395,true⟩ 11 = some sum805 ∧
    Risk.claim test.origin ⟨12,0,true⟩ 11 = some ⟨1200,2⟩ ∧
    claim .onDate test sources 11 ≠ some ⟨1200,2⟩ := by
  repeat' first | apply And.intro | rfl | decide



theorem rejectRewrite (m r p z) (diff : r ≠ test) : claim m r sources p ≠ some z := by
  intro k
  exact diff (onlyRequest k (show claim .onDate test sources 11 = some sum805 from rfl))

def changeHistory (f : Entry) := {sources with ledger := {bank with record := f}}
def wrongKey := {x395 with what := {x395.what with which := 8}}
def otherSource := {test.origin with b := {ShareBack.Trials.loan with file := {ShareBack.Trials.loan.file with source := 99}}}

theorem refused :
    claim .onDate (ask []) sources 11 = none ∧
    claim .onDate (ask [wire 5 12 10 0]) sources 11 = none ∧
    claim .onDate (ask [wire 4 12 10 395]) sources 11 = none ∧
    claim .onDate (ask [wrongKey]) sources 11 = none ∧
    claim .onDate {test with debtor := 11} sources 12 = none ∧
    claim .onDate {test with point := ⟨2,5⟩} sources 11 = none ∧
    claim .onDate {test with cut := ⟨2,7⟩} sources 11 = none ∧
    claim .onDate {test with origin := otherSource} (changeHistory otherSource) 11 = none ∧
    claim .onDate (ask []) (changeHistory (bookAt [])) 11 = none ∧
    claim .onDate (ask [wire 4 12 10 390,wire 5 12 10 5])
      (changeHistory (bookAt [wire 4 12 10 390,wire 5 12 10 5])) 11 = none := by
  repeat' first | apply And.intro | rfl

theorem noNotice :
    view {sources with notice := none} = none ∧
    view (withNotice {finding with fact := .silence}) = none ∧
    view (withNotice {finding with fact := .delay}) = none ∧
    view (withNotice {finding with fact := .paid}) = none ∧
    view (withNotice {finding with title := .agreement}) = none ∧
    view (withNotice {finding with history := otherSource}) = none ∧
    view (withNotice {finding with history := {test.origin with payer := 11}}) = none ∧
    view (withNotice {finding with history := {test.origin with t := ⟨2,2⟩}}) = none ∧
    view (withNotice {finding with against := 11}) = none ∧
    view (withNotice {finding with asOf := ⟨2,5⟩}) = none ∧
    view (withNotice {finding with known := ⟨2,5⟩}) = none ∧
    view (withNotice {finding with known := ⟨2,10⟩}) = none ∧
    view (withNotice {finding with authentic := .conflict}) = none := by
  repeat' first | apply And.intro | rfl

theorem unproved (m : Reading) (s : Sources)
    (bad : ¬ Verified test s ∨ ¬ Opening test s ∨
      ∀ w, s.notice = some w → w.fact = .silence ∨ w.title ≠ .recourse ∨
        w.history ≠ prefixAt test ∨ w.against ≠ 12 ∨ w.asOf ≠ point) :
    claim m test s 11 ≠ some sum805 := by
  have h : claim m test s 11 = none := by
    apply noEvidence
    rcases bad with v|o|a
    · exact .inl v
    · exact .inr (.inl o)
    right
    right
    intro w n b
    rcases a w n with quiet|wrong|story|who|whenAt
    · have e := b.fact
      simp [quiet] at e
    · exact wrong b.title
    · exact story b.history
    · exact who b.debtor
    · exact whenAt b.date
  rw [h]
  decide

theorem noLedger :
    view {sources with ledger := {bank with authentic := .no}} = none ∧
    view {sources with ledger := {bank with complete := .unknown}} = none ∧
    view {sources with ledger := {bank with noOtherTerms := .conflict}} = none ∧
    view {sources with ledger := {bank with known := ⟨2,7⟩}} = none ∧
    view {sources with ledger := {bank with asOf := ⟨2,7⟩}} = none ∧
    view {sources with seen := cut} = none ∧
    view (changeHistory (bookAt [])) = none ∧
    view (changeHistory (bookAt [{x395 with uid := 55}])) = none := by
  repeat' first | apply And.intro | rfl




private def records (r : Request) : Sources :=
  ⟨{bank with record := r.origin, asOf := r.cut},
    some {finding with history := prefixAt r, against := r.debtor, asOf := r.point, fact := .finalUnpaid},⟨2,9⟩⟩
private def run (r : Request) (p := 11) := claim .definitive r (records r) p
private def now (xs : List Step) := run (ask xs)
private def bill (xs : List Step) :=
  let r := ask xs
  (check .definitive r (records r) 11).map fun l => (l.whole,l.parts)

theorem deductions :
    now [x395,wire 7 11 10 100] = some ⟨605,2⟩ ∧
    now [wire 4 11 10 100,x395] = some ⟨605,2⟩ ∧
    now [wire 4 11 10 100,x395,wire 7 11 10 302] = some ⟨1,2⟩ ∧
    bill [wire 4 11 10 100,x395,wire 7 11 10 302] = some (sum805,⟨804,1,0⟩) ∧
    bill [wire 4 11 10 100,x395,wire 7 11 10 303] = some (sum805,⟨805,0,1⟩) ∧
    now [wire 4 11 10 100,x395,wire 7 11 10 303] = none ∧
    now [wire 4 11 10 400,x395] = some ⟨5,2⟩ ∧
    now [wire 4 11 10 401,x395] = none ∧
    now [x395,wire 8 11 10 401] = some ⟨3,2⟩ ∧
    now [x395,wire 7 12 10 1] = none ∧
    now [wire 4 12 10 390,wire 5 12 10 5] = some sum805 ∧
    now [wire 4 12 10 390,wire 6 12 10 5] = some sum805 ∧
    run (ask [wire 4 11 10 1,x395]) 10 = none := by
  repeat' first | apply And.intro | rfl

private def revised (e : Entry) := run {test with origin := e}
private def erroneous (xs : List Step) := revised {test.origin with steps := xs}

theorem structural :
    erroneous [wire 1 10 20 1000,x395] = none ∧
    erroneous [wire 1 10 20 1000,wire 2 11 20 200,x395] = none ∧
    erroneous [wire 1 10 20 1201,x395] = none ∧
    erroneous [wire 1 10 20 1200,wire 2 12 10 395] = none ∧
    now [{x395 with uid := 2}] = none ∧
    now [x395,wire 4 11 10 100] = none ∧
    now [x395,wire 9 11 10 1] = none ∧
    revised {test.origin with expense := .unknown} = none ∧
    revised {test.origin with terms := .unknown} = none ∧
    revised {test.origin with terms := ShareBack.Trials.next} = none ∧
    revised {test.origin with terms := ShareBack.Trials.contract (.price []) ⟨2,9⟩}
      = some sum805 ∧
    run {test with point := issue} = none ∧
    run {test with debtor := 10} = none ∧ run {test with debtor := 13} = none ∧
    now [wire 5 12 10 400] = none ∧ now [wire 5 12 10 401] = none := by
  repeat' first | apply And.intro | rfl



theorem unrelated :
    now [] = some ⟨1200,2⟩ ∧ now [wrongKey] = some ⟨1200,2⟩ ∧
    now [{x395 with deal := 19}] = some ⟨1200,2⟩ ∧
    now [wire 5 12 11 395] = some ⟨1200,2⟩ ∧
    now [Passive.Trials.act 5 (.paid 12 10 (.money 2) 395)] = some ⟨1200,2⟩ ∧
    now [x395,wire 7 11 12 100] = some sum805 ∧
    now [x395,wire 7 10 11 100] = some sum805 ∧
    now [x395,{wire 7 11 10 100 with deal := 18}] = some sum805 := by
  repeat' first | apply And.intro | rfl

def evenRows := [wire 4 11 10 100,wire 5 12 10 100,wire 7 11 10 20]
def oldEven := ending evenRows
def evenRequest := ofFile oldEven cut
def liquidated := Trial.book [x395]
def closedRequest := ofCase liquidated cut

theorem overlap :
    oldEven.payable cut = some ⟨⟨100,300,0⟩,⟨100,300,0⟩,150,550,⟨120,430,0⟩⟩ ∧
    check .definitive evenRequest (records evenRequest) 11 =
      some ⟨⟨900,3⟩,⟨1100,2⟩,⟨240,860,0⟩⟩ ∧
    run evenRequest = some ⟨860,2⟩ ∧
    Rational.valid liquidated cut (records closedRequest).seen = true ∧
    Rational.check liquidated cut (records closedRequest).seen 11 =
      some ⟨⟨15,3⟩,sum805,⟨0,805,0⟩⟩ ∧
    run closedRequest = some sum805 ∧
    Rational.check {liquidated with bankruptcy := .unknown} cut (records closedRequest).seen 11 = none ∧
    run (ofCase {liquidated with bankruptcy := .unknown} cut) = some sum805 := by
  repeat' first | apply And.intro | rfl

def seven : Request :=
  ⟨⟨charge 7 0,10,issue,[wire 1 10 20 7,wire 4 12 10 1,wire 7 11 10 2],.yes,.ordinary⟩,
    12,point,cut⟩
def two : Request :=
  ⟨{Fraction.Tests.ninety with steps := [wire 1 10 20 99,wire 4 11 10 49]},11,point,cut⟩

theorem edges :
    divide .definitive seven (records seven) = some ⟨⟨4,3⟩,⟨4,6⟩,⟨6,2⟩⟩ ∧
    run seven = some ⟨2,2⟩ ∧
    divide .definitive two (records two) = some ⟨⟨1,2⟩,⟨1,2⟩,⟨50,1⟩⟩ ∧
    burden .definitive two (records two) 10 = some ⟨50,1⟩ ∧
    run two 10 = none ∧ run two 11 = none := by
  repeat' first | apply And.intro | rfl




theorem sameNet :
    let xs := [wire 5 12 10 393,wire 7 11 10 1]
    now xs = some sum805 ∧ returned (ask xs) = 393 ∧ back (ask xs) 11 = 1 ∧
    bill xs = some (⟨807,2⟩,⟨2,805,0⟩) ∧ now [x395] = some sum805 ∧
    bill [x395] = some (sum805,⟨0,805,0⟩) ∧
    claim .onDate (ask xs) sources 11 = none := by
  dsimp only
  repeat' first | apply And.intro | rfl



theorem mustBeZero {r : Request} (f : face r = 1200) (x : returned r = 395)
    {m s p} (c : claim m r s p = some sum805) : back r p = 0 := by
  have a := ((claim_iff ..).mp c).2.2.2
  simp only [sum805,f,x,Nat.mul_two] at a
  omega

end Dogma.Plural.LossFinding.Tests
