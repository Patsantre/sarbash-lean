import Dogma.ReturnBeforeExpenseBalance
import Dogma.ReimbursementCostTests

set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 40000
namespace Dogma.Repeat.ReturnBeforeExpense.Tests
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (actual Dossier)



def row (i t : Nat) (f : Life.Fact) : Life.Event := ⟨i,73,6,t,f⟩
def paid (i t a b n : Nat) := row i t (.paid a b 22 n)
def reg (i t n : Nat) (j := 102) : ReimbursementCost.Payment :=
  ⟨6,⟨i,t,73,22,44,22,n,j,.repeatRegress⟩,301,none⟩
def put (i t n : Nat) (j := 102) (k := 105) : Cash := ⟨i,73,6,t,j,k,11,22,n⟩
def doc (k j t n : Nat) : Integrated.Document := ⟨k,⟨j,6,t,44,22,n⟩⟩
def demand := doc 803 102 13 100
def first := reg 104 14 40
def last := reg 105 15 60
def early35 := put 106 14 35
def note (x : Cash) (k := 803) : Note := ⟨x,.document k⟩
def silent : Packet := ⟨⟨6,80⟩,⟨.yes,.yes⟩,⟨.yes,.yes⟩,[]⟩
def ask (v : FilingReview.Reading) : Question :=
  ⟨101,[⟨102,.yes,false⟩],⟨⟨.delivery,.literal⟩,.fullDocument,v⟩,.each,.both⟩

def file (ps : List Cash) (rs : List ReimbursementCost.Payment := []) (v := FilingReview.Reading.filing1239)
    (docs := [demand]) (ground : Option Bool := some true)
    (charges := [paid 102 12 44 11 100]) : Dossier :=
  let xs := [row 91 1 .opened,row 92 2 (.security 22 100 false),paid 101 10 22 11 100]++charges
  let st : Model.Input := ⟨⟨⟨73,11,22,33,44,100,true⟩,6,xs⟩,some 6,
    {Comparison.rules with reimbursements:=[]}⟩
  let f : E.Facts :=
    ⟨fun id => some ⟨6,if id=102 then 12 else 2,{refund:=ground}⟩,
     fun _ _ => some ⟨6,2,⟨some 6,some true⟩⟩⟩
  let know := fun id => some (E.Dated.mk 6 (if id=102 then 12 else 2)
    (Awareness.mk (some false) (some false)))
  let lots := if rs.isEmpty then [] else [ReimbursementCost.Lot.mk 301 ⟨6,3⟩ 22 22 100]
  ⟨⟨⟨st,f,know,{},[]⟩,docs,ps⟩,⟨lots,[],[],rs⟩,silent,ask v⟩

def earlyCash := file [early35]
def ns := [note early35]
def results (d : Dossier) (idx : List Note := []) :=
  (review d idx).answers.map fun t => t.items.map (fun x => x.event.decision)
def why (d : Dossier) :=
  match (review d).strictResult with
  | .error (.history f) => some f
  | _ => none
def info (d : Dossier) (idx : List Note := []) :=
  (review d idx).trials.map fun a => a.2.map fun x =>
    (x.legacy,x.referenceOK,x.beforeDecision,x.expense,x.returned,x.pass)
def mid35 := put 106 15 35
def between := file [mid35] [first,reg 105 16 60] .proportional
def paid35 := file [put 106 16 35] [first,last] .receipt1238

def both (v : FilingReview.Reading) (ps : List Cash) (rs : List ReimbursementCost.Payment := []) :=
  let q := ask v
  {file ps rs v [doc 803 102 13 35,doc 804 109 25 65] (some true)
     [paid 102 12 44 11 35,paid 109 24 44 11 65] with
    question:={q with unit:=.together,costs:=[⟨102,.yes,false⟩,⟨109,.yes,false⟩]}}
def cashA := put 117 26 35 102 111
def cashB := put 118 27 35 109 112
def idx2 := [note cashA,note cashB 804]
def earlyTwo := both .filing1239 [cashA,cashB]
def mixedTwo := both .filing1239 [cashA,cashB] [reg 111 29 35,reg 112 30 65 109]
def modes (ps : List Cash) (rs : List ReimbursementCost.Payment) (idx : List Note) :=
  [FilingReview.Reading.filing1239,.receipt1238,.proportional,.firstReceipt,.fullReceipt].map
    fun v => results (file ps rs v) idx
def after40 := put 106 15 35
def paidInPart := file [after40] [first] .proportional
def at40 := file [] [first] .receipt1238
def net (d : Dossier) :=
  let es := (review d).events
  (Integrated.Tests.net 11 es,Integrated.Tests.net 44 es,Integrated.Tests.net 22 es)
def piece (n : Nat) (j := 102) : Inbox.Only.Part := ⟨j,22,11,.restitution,n⟩
def again (d : Dossier) (idx : List Note) (ps : List Inbox.Only.Part) :=
  (review d idx).answers.map fun t => Inbox.Only.together .exclusive t ps
def afterEarly := file [early35] [reg 104 15 40,reg 105 16 60]
def returnAgain (n : Nat) := put 107 17 n
def twice (n : Nat) := file [early35,returnAgain n]
def twiceIdx (n : Nat) := ns++[note (returnAgain n)]
def badLater := file [early35,put 107 17 30 102 104] [reg 104 15 40,reg 105 16 60]
def withGround (g : Option Bool) := file [early35] [] .filing1239 [demand] g
def atEmployee (b : ReimbursementCost.Book) :=
  ReimbursementCost.Tests.file b 80 .filing1239 [Inbox.Only.Cases.restore 36 35]
def employeeNotes (n : Nat) := [note (Inbox.Only.Cases.restore 36 35) n]
def mismatch (v : FilingReview.Reading) (xs : List Cash) :=
  let d := both v xs [reg 112 27 65 109]
  {d with prior:={d.prior with documents:=[doc 803 102 13 35]}}
def onB := {cashB with order:=28}
def conditions (d : Dossier) (idx : List Note) :=
  (review d idx).accepted.map fun w =>
    w.plan.course.map fun a => (a.history.e.file.noRetention,a.row.facts.noRetention)

def fromPath (v : FilingReview.Reading) :=
  let openCost := actual (file [] [] v [])
  let link : Immediate.Link := ⟨101,102,.yes,false⟩
  let submit : Pathway.Step := ⟨803,73,102,⟨6,13⟩,44,22,.submit,100⟩
  let plan := (ask v).plan
  (Pathway.examine openCost (link.join .absent .absent) ⟨6,80⟩ plan [submit,step early35]).map
    fun b => b.versions.map fun a => match a.result with
      | .ok z => Except.ok (assess z.h plan a.rights)
      | .error e => Except.error (e.step.id,e.reason)

def atReceipt := file [early35] [] .receipt1238

theorem earlyReturn :
    fromPath .filing1239=some [.ok (.due 22 11 100 65)] ∧
    fromPath .receipt1238=some [.error (106,.noGround)] ∧
    (review earlyCash ns).strictResult=.error (.history (.payment ⟨106,102,.noReceipt⟩)) ∧
    (review earlyCash ns).previous.strictResult.2=
      .error (.history (.history (.payment ⟨106,102,.noReceipt⟩))) ∧
    (review earlyCash ns).events.map Life.Event.id=[91,92,101,102,106] ∧
    (review earlyCash ns).events.getLast?=some (paid 106 14 11 22 35) ∧
    net earlyCash=(165,-100,-65) ∧
    (actual earlyCash).input.story.rules.reimbursements=[] ∧
    (actual earlyCash).base.offers=[] ∧
    (review earlyCash ns).accounts=[[⟨102,100,0,0,35,35,.due 22 11 100 65,
      some ⟨22,11,some ⟨100,65,100⟩⟩⟩]] ∧
    info atReceipt ns=[[(some .noReceipt,true,some .pending,0,0,false)]] ∧
    results atReceipt ns=[] ∧
    (review atReceipt ns).events=(review earlyCash ns).events := by
  repeat' first | apply And.intro | rfl

theorem repeated :
    again earlyCash ns [piece 65]=[true] ∧ again earlyCash ns [piece 66]=[false] ∧
    again earlyCash ns [piece 35,piece 35]=[false] ∧
    again earlyCash ns [piece 35,piece 30]=[true] ∧
    again earlyCash ns [{piece 1 with what:=.substituteRecourse}]=[false] ∧
    again earlyCash ns [{piece 1 with against:=44}]=[false] ∧
    results (twice 65) (twiceIdx 65)=[[.due 22 11 100 0]] ∧
    results (twice 66) (twiceIdx 66)=[] ∧
    results (file [early35,returnAgain 65,put 108 18 1])
      (twiceIdx 65++[note (put 108 18 1)])=[] ∧
    results afterEarly ns=[[.due 22 11 100 65]] ∧
    results (file [early35,returnAgain 65] [reg 104 15 40,reg 105 16 60]) ns=
      [[.due 22 11 100 0]] ∧
    results (file [early35,returnAgain 66] [reg 104 15 40,reg 105 16 60]) ns=[] ∧
    results (file [early35] [reg 104 15 40,reg 105 16 60] .receipt1238) ns=[] := by
  repeat' first | apply And.intro | rfl

theorem instalments :
    modes [] [first] []=[[[.due 22 11 100 100]],[[.partialReceipt 40 100]],
      [[.due 22 11 40 40]],[[.due 22 11 100 100]],[[.pending]]] ∧
    (review at40).accounts=[[⟨102,60,40,40,0,0,.partialReceipt 40 100,some ⟨22,11,none⟩⟩]] ∧
    modes [after40] [first] [note after40]=[[[.due 22 11 100 65]],[],
      [[.due 22 11 40 5]],[[.due 22 11 100 65]],[]] ∧
    (review paidInPart [note after40]).accounts=[[⟨102,60,40,40,35,0,.due 22 11 40 5,
      some ⟨22,11,some ⟨40,5,0⟩⟩⟩]] ∧
    again paidInPart [note after40] [piece 5]=[true] ∧
    again paidInPart [note after40] [piece 6]=[false] ∧
    again paidInPart [note after40] [piece 40]=[false] ∧
    why between=some (.payment ⟨106,102,.incomplete 100 40⟩) ∧
    info between [note mid35]=[[(some (.incomplete 100 40),true,some (.due 22 11 40 40),40,0,true)]] ∧
    modes [mid35] [first,reg 105 16 60] [note mid35]=
      [[[.due 22 11 100 65]],[],[[.due 22 11 100 65]],[[.due 22 11 100 65]],[]] ∧
    results (file [put 106 15 41] [first,reg 105 16 60] .proportional)
      [note (put 106 15 41)]=[] ∧
    results (file [after40] [first] .proportional []) [⟨after40,.receipt 104⟩]=[[.due 22 11 40 5]] ∧
    results (file [after40] [first] .proportional []) [⟨after40,.receipt 105⟩]=[] := by
  repeat' first | apply And.intro | rfl

def change (r : Cash) := results (file [r]) [note r]
def election (e : ElectionRule) :=
  let q := earlyCash.question
  {earlyCash with question:={q with plan:={q.plan with election:=e}}}

theorem forged :
    results earlyCash []=[] ∧ results earlyCash [note early35 801]=[] ∧
    results earlyCash [note early35,note early35]=[] ∧
    results earlyCash [note {early35 with id:=107}]=[] ∧
    results earlyCash [note {early35 with amount:=36}]=[] ∧
    results (file [{early35 with settledBy:=999}]) ns=[] ∧
    change {early35 with settledBy:=102}=[] ∧
    change {early35 with payer:=33}=[] ∧ change {early35 with payee:=33}=[] ∧
    change {early35 with payee:=44}=[] ∧ change {early35 with debt:=74}=[] ∧
    change {early35 with source:=101}=[] ∧ change {early35 with id:=803}=[] ∧
    change {early35 with id:=101}=[] ∧ change {early35 with order:=13}=[] ∧
    change {early35 with order:=81}=[] ∧ change {early35 with amount:=0}=[] ∧
    results (file [early35,{early35 with order:=15}]) [note early35,note {early35 with order:=15}]=[] := by
  repeat' first | apply And.intro | rfl

theorem hiddenFailure :
    why badLater=some (.payment ⟨106,102,.noReceipt⟩) ∧
    info badLater ns=[[(some .noReceipt,true,some (.due 22 11 100 100),0,0,true),
      (some .wrongReceipt,false,some (.due 22 11 100 65),100,35,false)]] ∧
    results badLater ns=[] ∧
    results (file [early35,{returnAgain 30 with payee:=33}])
      [note early35,note {returnAgain 30 with payee:=33}]=[] ∧
    results (file [early35,{returnAgain 30 with id:=803}])
      [note early35,note {returnAgain 30 with id:=803}]=[] ∧
    results (file [early35] [] .filing1239 [doc 803 102 15 100]) ns=[] ∧
    results (file [early35] [] .filing1239 [doc 803 102 13 99]) ns=[] ∧
    results (file [early35] [] .filing1239 [doc 803 102 13 100,doc 805 102 14 100]) ns=[] := by
  repeat' first | apply And.intro | rfl

theorem noAutomaticRight :
    conditions earlyCash ns=[[(.yes,true)]] ∧ conditions (withGround none) ns=[[(.unknown,true)]] ∧
    results (withGround (some false)) ns=[] ∧
    results (file [] [first,last] .receipt1238 [demand] (some false))=[] ∧
    results (file [early35] [] .filing1239 []) ns=[] ∧
    results (election .recorded) ns=[] ∧ results (election .paymentsOnly) ns=[] ∧
    results {earlyCash with question:={earlyCash.question with costs:=[⟨102,.yes,true⟩]}} ns=[] ∧
    results {earlyCash with packet:={silent with sent:=⟨.no,.yes⟩,delivered:=⟨.no,.yes⟩}} ns=[] := by
  repeat' first | apply And.intro | rfl

theorem oneReading :
    results earlyTwo idx2=[[.due 22 11 35 0,.due 22 11 65 30]] ∧
    results mixedTwo idx2=[[.due 22 11 35 0,.due 22 11 65 30]] ∧
    again earlyTwo idx2 [piece 30 109]=[true] ∧ again earlyTwo idx2 [piece 30]=[false] ∧
    results earlyTwo [note cashA 804,note cashB 803]=[] ∧
    results (both .filing1239 [cashA,{cashB with settledBy:=111}])
      [note cashA,note {cashB with settledBy:=111} 804]=[] ∧
    results (mismatch .filing1239 [cashA]) [note cashA]=[[.due 22 11 35 0,.unproved]] ∧
    results (mismatch .receipt1238 [onB])=[[.pending,.due 22 11 65 30]] ∧
    results (mismatch .filing1239 [cashA,onB]) [note cashA]=[] ∧
    results (mismatch .receipt1238 [cashA,onB]) [note cashA]=[] := by
  repeat' first | apply And.intro | rfl

open ReimbursementCost.Tests (employee giftBook bothBooks)
theorem costMatters :
    why (atEmployee employee)=some (.primary (.recovery 40 .wrongPersons)) ∧
    (review (atEmployee employee) (employeeNotes 130)).roleResult=
      .error (.history (.payment ⟨36,20,.noReceipt⟩)) ∧
    (actual (atEmployee employee))=(actual (atEmployee giftBook)) ∧
    (review (atEmployee employee)).events=(review (atEmployee giftBook)).events ∧
    (review (atEmployee employee)).previous.accounts=[⟨20,100,some 100⟩] ∧
    (review (atEmployee giftBook)).previous.accounts=[⟨20,100,some 0⟩] ∧
    (review (atEmployee bothBooks)).previous.accounts=[⟨20,100,some 40⟩] ∧
    results (atEmployee employee) (employeeNotes 130)=[[.due 2 1 100 65]] ∧
    results (atEmployee giftBook) (employeeNotes 130)=[] ∧
    results (atEmployee bothBooks) (employeeNotes 130)=[] := by
  repeat' first | apply And.intro | rfl


def oldAnswers (d : Dossier) :=
  (ReimbursementCost.compareAt d).bind (fun a => a.toOption.bind fun p => p.2.toOption)

def withDirect : Dossier :=
  let d := file [put 106 15 35] [] .filing1239 [demand] (some true)
    [paid 102 12 44 11 100,paid 109 14 11 44 100]
  let s := d.prior.base.story
  let tags := {s.rules with reimbursements:=[⟨109,102,.refund⟩]}
  {d with prior:={d.prior with base:={d.prior.base with story:={s with rules:=tags}}}}

theorem directInput :
    beforePayment earlyCash.prior silent (ask .filing1239) ns=review earlyCash ns ∧
    (beforePayment earlyCash.prior silent (ask .filing1239) ns).strictResult=
      .error (.history (.payment ⟨106,102,.noReceipt⟩)) ∧
    ((review earlyCash ns).conditions.map (fun xs => xs.map (·.retentionPossible)))=[[false]] ∧
    ((review (withGround none) ns).conditions.map (fun xs => xs.map (·.retentionPossible)))=[[true]] ∧
    results withDirect [note (put 106 15 35)]=[] ∧
    results paid35=[[.due 22 11 100 65]] ∧
    oldAnswers paid35=some (review paid35).answers ∧
    oldAnswers at40=some (review at40).answers ∧
    oldAnswers (file [] [])=some (review (file [] [])).answers := by
  repeat' first | apply And.intro | rfl

theorem firstReceiptRisk :
    let d := file [put 106 15 65] [first] .firstReceipt
    (review d [note (put 106 15 65)]).accounts=[[⟨102,60,40,40,65,25,
      .due 22 11 100 35,some ⟨22,11,some ⟨100,35,60⟩⟩⟩]] ∧
    results (file [put 106 15 65] [first] .proportional) [note (put 106 15 65)]=[] ∧
    results (file [put 106 15 35,put 107 16 6] [first] .proportional)
      [note (put 106 15 35),note (put 107 16 6)]=[] ∧
    results (file [put 106 15 35,put 107 16 5] [first] .proportional)
      [note (put 106 15 35),note (put 107 16 5)]=[[.due 22 11 40 0]] := by
  repeat' first | apply And.intro | rfl

end Dogma.Repeat.ReturnBeforeExpense.Tests
