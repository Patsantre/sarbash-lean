import FixPlanProof
import FixReturn
import FixFilingLink
import FixChoice




set_option autoImplicit false
namespace Revision.Integrated
open Life Life.Ledger Mixed



structure Document where
  key : Nat
  filing : Filing
  deriving Repr, DecidableEq

structure Request where
  base : ProposalCheck.Request
  documents : List Document := []
  payouts : List DerivedReturn.Payout := []

def Request.input (s : Request) := s.base.input
def Request.visibleDocs (s : Request) :=
  s.documents.filter fun d => decide (d.filing.day ≤ s.input.story.raw.asOf)

structure Entry where
  key : Nat
  row : FilingReview.Row
  deriving Repr, DecidableEq

def Entry.document (e : Entry) : Document := ⟨e.key,e.row.filing⟩



def entry (z : DerivedReturn.Report) (rs : List FilingReview.Receipt)
    (docs : List Document) (d : Document) : Entry :=
  let r := FilingReview.row z.primary rs (docs.map Document.filing) d.filing
  let collision :=
    if (docs.filter (fun x => x.key == d.key)).length > 1 then
      some (FilingReview.Problem.duplicateDocument d.key)
    else match FilingReview.conflict (z.posted.map DerivedReturn.Payout.event) [] d.filing with
      | some p => some p
      | none => r.collision
  ⟨d.key, {r with collision := collision}⟩

structure Report where
  ledger : DerivedReturn.Report
  planIssues : List PlanCheck.Issue
  offers : List ProposalCheck.Row
  money : List FilingReview.Receipt
  documents : List Entry

def Report.answer (z : Report) := z.ledger.primary
def Report.history (z : Report) := z.ledger.history
def Report.filings (z : Report) : FilingReview.Audit :=
  ⟨z.answer,z.money,z.documents.map Entry.row⟩



structure View where
  regress : FilingReview.Report
  balance : DerivedReturn.Balance
  documents : List Entry
  offers : List ProposalCheck.Row
  planIssues : List PlanCheck.Issue
  deriving Repr

def Report.query (z : Report) (j : EventId) : View :=
  ⟨z.filings.report j,z.ledger.balance j,
   z.documents.filter (fun d => d.row.filing.source == j),
   z.offers.filter (fun r => r.offer.source == j),
   z.planIssues.filter (fun r => r.source == j)⟩

structure Available where
  right : FilingReview.Accrual
  returned : Money
  remaining : Money
  deriving Repr, DecidableEq



def Report.before (z : Report) (j : EventId) (day : Day) (pos : Nat) : Option Available :=
  let paid := DerivedReturn.spent j (z.ledger.posted.filter fun r =>
    FilingReview.earlier day pos r.event)
  (z.filings.fullBefore j day pos).map fun x => ⟨x,paid,x.amount - paid⟩

structure Policy where
  plan : Bool := false
  proposals : Bool := false
  balance : Bool := false
  deriving Repr, DecidableEq

def journal : Policy := {}
def strict : Policy := ⟨true,true,true⟩

def Report.hasPlan (z : Report) : Bool := z.planIssues.isEmpty
def Report.offersOK (z : Report) : Bool := ProposalCheck.passes z.offers
def Report.filingsOK (z : Report) : Bool :=
  z.documents.all fun d => d.row.valid .checkBalance

def Report.passes (z : Report) (p : Policy) : Bool :=
  (!p.plan || z.hasPlan) && (!p.proposals || z.offersOK) && (!p.balance || z.filingsOK)

inductive Error where
  | history (why : DerivedReturn.Error)
  | checks (requested : Policy) (report : Report)



def publish (p : Policy) (z : Report) : Except Error Report :=
  if z.passes p then .ok z else .error (.checks p z)

def assemble (s : Request) (z : DerivedReturn.Report)
    (ok : DerivedReturn.evaluate s.input s.payouts = .ok z) : Report :=
  let rs := FilingReview.payments s.input
  let docs := s.visibleDocs
  ⟨z,PlanCheck.diagnose z.primary,
    ProposalCheck.inspect s.base z.primary (DerivedReturn.graph.mp ok).run,
    rs,docs.map (entry z rs docs)⟩

def evaluate (s : Request) (p : Policy := journal) : Except Error Report :=
  match ok : DerivedReturn.evaluate s.input s.payouts with
  | .error e => .error (.history e)
  | .ok z => publish p (assemble s z ok)


def migrate (i : Input) (offers : List ProposalCheck.Offer) (h : ProposalCheck.Encodes i offers) :
    Request := ⟨ProposalCheck.restore i offers h,[],[]⟩



structure Legacy where
  answer : Answer
  planIssues : List PlanCheck.Issue
  observations : List ProposalCheck.Observation

def observe (i : Input) (extra : List ProposalCheck.Key := []) : Except Revision.Error Legacy :=
  (Revision.evaluate i).map fun a =>
    ⟨a,PlanCheck.diagnose a,ProposalCheck.legacy a extra⟩

end Revision.Integrated
