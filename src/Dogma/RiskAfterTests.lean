import Dogma.RiskAfterExpenses
import Dogma.RiskGroupFileTests
set_option autoImplicit false
set_option maxHeartbeats 23000000
set_option maxRecDepth 30000
namespace Dogma.Indemnify.Dossier.Group.SaleFile.Litigation.Tests
open Indemnify.Trials (day window remit)
open Sale.Tests (participation transfer)

def make (scope : Scope) (born : Moment) (buy := day 3) (actor := 9) : File :=
  let a := {Group.Tests.text with subject:=.own 17,rate:=.fraction 10000 none}
  let r := {participation with former:=born,acquired:=buy}
  let t : Term := ⟨a,123,scope⟩
  let doc : Signed := ⟨⟨12,31,r,a,.yes⟩,t,.yes⟩
  let cl := {Group.Tests.claim actor with born:=born,known:=day 6}
  let c : Sale.Case := ⟨transfer,r,a,Indemnify.Trials.event a,cl.filing,Indemnify.Trials.loss a 64 5⟩
  ⟨doc,some cl,t,c,.no,window,[],⟨.yes,[]⟩⟩

def f := make .creditor (day 4)
def extra := {f.facts.loss with gross:=7,id:=65,unit:=65}
def ok := some (Survival.judgment .valid)
def view (q : File) (ls := [extra]) := bill q ls ok Survival.standard
def answer (p a : Nat) (s := Evidence.yes) :=
  some (p,s,[(Survival.Status.valid,some (Sale.Document.account p a))])

theorem date :
    SaleFile.admissible f=false ∧ Reading.read f ok Survival.standard=none ∧
    Litigation.admissible f=true ∧
    (Litigation.read f ok Survival.standard).map (fun z => z.2.2.map fun y => y.2.2)=
      some [some (Sale.Document.account 0 5)] ∧
    view f=answer 0 12 ∧ view (make .creditor (day 4) (day 3) 8)=answer 0 12 ∧
    view (make (.prior (day 3)) (day 4))=answer 0 0 .no ∧
    view (make (.prior (day 3)) (day 1))=answer 0 12 ∧
    view (make (.prior (day 4)) (day 1))=none := by
  repeat' first | apply And.intro | rfl

theorem hours :
    view (make (.prior ⟨3,2⟩) ⟨3,1⟩ ⟨3,2⟩)=answer 0 12 ∧
    view (make (.prior ⟨3,2⟩) ⟨3,2⟩ ⟨3,2⟩)=answer 0 0 .no ∧
    view (make (.prior ⟨3,2⟩) ⟨3,3⟩ ⟨3,2⟩)=answer 0 0 .no ∧
    view (make .creditor ⟨3,3⟩ ⟨3,2⟩)=answer 0 12 ∧
    view (make .creditor (day 5))=answer 0 12 ∧
    view (make .creditor ⟨5,1⟩)=answer 0 0 .no ∧
    view (make .creditor (day 4) (day 5))=none := by
  repeat' first | apply And.intro | rfl

def target (p : Person) : File :=
  let r := {f.facts.report with fact:=.demand 9 .privatePerson p}
  {f with facts:={f.facts with report:=r},evidence:=f.evidence.map fun y => {y with filing:=r}}
def missing := some (0,Evidence.unknown,[(Survival.Status.valid,(none : Option Sale.Document.Ledger))])
theorem unity :
    view (target 2)=none ∧ view {f with evidence:=none}=missing ∧
    view {f with evidence:=some (Group.Tests.claim 8)}=missing ∧
    view f [{extra with event:=13}]=none ∧ view f [{extra with bearer:=3}]=none ∧
    view f [{extra with contract:=32}]=none ∧ view f [{extra with since:=day 4}]=none ∧
    view f [{extra with id:=64}]=none ∧ view f [{extra with unit:=64}]=none ∧
    view f [{extra with restored:=1}]=none ∧
    view {f with payments:=[remit 2 5]}=answer 5 12 ∧
    view {f with payments:=[remit 2 5]} [extra,extra]=none ∧
    view {f with payments:=[remit 3 5]}=none ∧
    view {f with payments:=[remit 2 13]}=some (13,.yes,[(.valid,some ⟨12,12,0,1⟩)]) := by
  repeat' first | apply And.intro | rfl

end Dogma.Indemnify.Dossier.Group.SaleFile.Litigation.Tests
