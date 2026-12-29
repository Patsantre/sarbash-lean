import IntegratedCases
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
namespace Revision.Integrated.Tests
open Life Life.Ledger Mixed Revision.Comparison

def alternatives (s : Request) := (evaluate s strict).map fun z => z.answer.remedies 4
def personal (pick : Option Path) := request (pair "" 1 0 none pick)
def known : Request :=
  let t := personal (some .refund)
  {t with base := {t.base with awareness := fun _ => some ⟨4,4,⟨some false,some true⟩⟩}}

def reroute (q : Path) :=
  let i := Revision.Tests.pay (Revision.Tests.fixture 1) 5 2 1 .repeatRegress
  recorded (Revision.Tests.pay i 6 (if q = .refund then 1 else 2) 1 q)


theorem personal_choices :
    alternatives (personal none) =
      .ok (.alternative ⟨4,.refund,4,1,1,0⟩,.alternative ⟨4,.repeatRegress,4,2,1,0⟩) ∧
    alternatives (personal (some .refund)) =
      .ok (.title ⟨4,.refund,4,1,1,0⟩ (.payable 1),.gap .incompatible) ∧
    alternatives (personal (some .repeatRegress)) =
      .ok (.gap .incompatible,.title ⟨4,.repeatRegress,4,2,1,0⟩ (.payable 1)) ∧
    run (reroute .refund) = .error (.history (.primary (.recovery 6 .incompatible))) ∧
    run (reroute .repeatRegress) = .error (.history (.primary (.recovery 6 (.aboveLimit 0)))) ∧
    (evaluate known strict).map (fun z =>
      (z.answer.choice 4,(z.answer.explain 4 .repeatRegress).status)) =
      .ok (some .refund,some .excluded) := by
  repeat' first | apply And.intro | rfl

def offsetCase (i : Model.Input) (d : Notice.File) : Request :=
  {base := {story := i,offsets := d}}

open Notice.Tests in
def offsetCases : List (String × Request) :=
  let short := dossier (statement 2) 2 true
  let sign := fun (k : Nat) => if k = 9 then some ({statement 1 with byWhom := 1} : B.Statement) else some (statement 1)
  let mixed := {Notice.Tests.separate with statements := sign}
  [("G09-same",offsetCase twice reused),("G09-two",offsetCase twice Notice.Tests.separate),
   ("G09-title",offsetCase twice {Notice.Tests.separate with titles := fun _ => some ⟨2,1,⟨1,1⟩⟩}),
   ("G10-whole",offsetCase once short),("G10-partial",offsetCase once {short with reading := .partialAmount}),
   ("G10-absent",offsetCase (history 2 []) Notice.Tests.separate),("G10-mixed",offsetCase twice mixed),
   ("G10-opposite",offsetCase {twice with rules := {twice.rules with offsetBy := .creditor}} mixed)]

theorem setoffs :
    offsetCases.map (fun t => run t.2) =
      [.error (.history (.primary (.offset (.rejected 3 .statementLimit)))),.ok 0,
       .error (.history (.primary (.offset (.rejected 3 .titleLimit)))),
       .error (.history (.primary (.offset (.rejected 2 .shortfall)))),.ok 1,.ok 2,
       .error (.history (.primary (.offset (.rejected 3 .signer)))),
       .error (.history (.primary (.offset (.rejected 2 .signer))))] := rfl

def future (payer amount day : Nat) (marked := true) : Request :=
  let es := [tick 1 .opened,tick 2 (.paid 2 1 2 2),⟨3,17,2,3,.paid payer 2 2 amount⟩]
  let ms := if marked then [Model.Recourse.mk 3 2 .refund] else []
  let b : Model.Input := ⟨⟨⟨17,1,2,3,4,1,true⟩,day,es⟩,some day,{rules with reimbursements := ms}⟩
  recorded ⟨b,early {refund := some true},{}⟩

theorem g11 :
    run (future 1 1 1) = .ok 0 ∧ run (future 1 1 2) = .ok 0 ∧
    run (future 3 1 1) = .error (.history (.primary (.recovery 3 .wrongPersons))) ∧
    run (future 1 2 1) = .ok 0 ∧
    run (future 1 2 2) = .error (.history (.primary (.recovery 3 (.aboveLimit 1)))) ∧
    run (future 1 0 1) = .ok 0 ∧ run (future 1 0 2) = .error (.history (.primary (.recovery 3 .zero))) ∧
    run (future 1 1 1 false) = .error (.history (.primary (.original
      (.chronology (.atEvent 2 ⟨3,17,2,3,.paid 1 2 2 1⟩ (.wrongPerson .payer 1)))))) := by
  repeat' first | apply And.intro | rfl

open FilingReview.Tests in
def double (swap : Bool) : Request :=
  let i := twin 10
  let tags := if swap then [Model.Recourse.mk 8 7 .repeatRegress,⟨9,6,.refund⟩]
    else i.story.rules.reimbursements
  recorded {i with story := {i.story with rules := {i.story.rules with reimbursements := tags}}}

open FilingReview.Tests in
def singleConflict : Request :=
  let i := single 10
  let b := i.story
  recorded {i with story := {b with
    raw := {b.raw with events := b.raw.events.map fun e =>
      if e.id = 9 then {e with fact := .paid 1 4 2 1} else e}
    rules := {b.rules with reimbursements := [⟨8,6,.repeatRegress⟩,⟨9,6,.refund⟩]}}}

def chosen (s : Request) := (evaluate s strict).map fun z =>
  (z.answer.choice 6,z.answer.choice 7,(z.query 6).balance.dueToDebtor)

theorem g12 :
    chosen (double false) = .ok (some .repeatRegress,some .refund,some 1) ∧
    chosen (double true) = .ok (some .refund,some .repeatRegress,none) ∧
    run singleConflict = .error (.history (.primary (.recovery 9 .incompatible))) ∧
    run (recorded DerivedReturn.Tests.twinInput [] []
      [DerivedReturn.Tests.t1,DerivedReturn.Tests.t2]) = .ok 0 ∧
    run (recorded DerivedReturn.Tests.twinInput [] []
      [DerivedReturn.Tests.t1,{DerivedReturn.Tests.t2 with settledBy := 7}]) =
      .error (.history (.payment ⟨10,6,.wrongReceipt⟩)) := by
  repeat' first | apply And.intro | rfl

open FilingReview.Tests in
def stocks (long : Bool) : Request :=
  let n := if long then 3 else 2
  let es := [event 1 .opened,event 2 (.security 2 2 false),cash 3 2 1 1,
    event 4 (.offsetApplied 2 1)] ++ (if long then [cash 5 2 1 1] else []) ++
    [cash 6 4 1 (if long then 2 else 1)]
  let i : Input := ⟨⟨⟨⟨51,1,2,3,4,n,true⟩,10,es⟩,some 10,FilingReview.Tests.rules⟩,
    evidence none,letters⟩
  recorded i [⟨6,.excess,.repeatRegress⟩]

theorem g13 :
    (evaluate (stocks false)).map (fun z => z.answer.review 6 .repeatRegress) =
      .ok (.gap .outsideScope) ∧
    (evaluate (stocks true) strict).map (fun z => z.answer.review 6 .repeatRegress) =
      .ok (.title ⟨6,.repeatRegress,4,2,2,0⟩ (.payable 2)) := ⟨rfl,rfl⟩

def thresholds (s : Request) :=
  (evaluate s strict).map fun z =>
    let v := z.query 4
    ([.filing1239,.receipt1238,.firstReceipt,.proportional,.fullReceipt].map
      (v.regress.effect .checkBalance),v.balance.dueToSurety,v.balance.dueToDebtor)

theorem g14 :
    thresholds part = .ok ([.accrued 2 1 2,.partialReceipt 1 2,.accrued 2 1 2,
      .accrued 2 1 1,.pending],some 1,none) ∧
    run {part with payouts := [{back with order := 7}]} =
      .error (.history (.payment ⟨6,4,.incomplete 2 1⟩)) := ⟨rfl,rfl⟩

end Revision.Integrated.Tests
