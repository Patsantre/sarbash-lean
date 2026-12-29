import Dogma.RiskAfterExpenses





set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace Dogma.Indemnify.Dossier.Group.SaleFile.Litigation.Suits
open Sale.Document (account Ledger)
open Reading (status common)

abbrev Wire := Item Delivery
abbrev Mark := Key × Wire

structure Row where
  caseFile : File
  extra : List Loss
  deriving DecidableEq, Repr

structure Book where
  form : Signed
  transfer : Bond
  date : Window
  decision : Survival.Resolution
  marks : List Mark
  full : Evidence
  rows : List Row

def key (r : Row) := r.caseFile.facts.report.caseId
def expenses (r : Row) := r.caseFile.facts.loss :: r.extra
def marked (r : Row) : List Mark := r.caseFile.payments.map (fun e => (key r,e))
def transfers (r : Row) := r.caseFile.payments ++ r.caseFile.recovery.other



def attachment (b : Book) (r : Row) : Signed :=
  let d := b.form.original
  let e := r.caseFile.facts.sale
  {b.form with original:={d with deed:={d.deed with former:=e.former,cause:=e.cause}}}

def gross (r : Row) :=
  owing r.caseFile r.extra Survival.standard .valid

def checked (b : Book) (r : Row) :=
  let f := r.caseFile
  f.agreement == attachment b r && f.facts.base == b.transfer && f.date == b.date &&
    f.facts.incident.key == key r && f.terms.scope == Scope.creditor &&
    f.terms.text.rate == Rate.fraction 10000 none && f.terms.text.ownValid &&
    ready f r.extra && status f == Evidence.yes &&
    Survival.states f.facts.terms f.date (some b.decision) == [Survival.Status.valid] &&
    (gross r).isSome

def Checked (b : Book) (r : Row) :=
  r.caseFile.agreement = attachment b r ∧ r.caseFile.facts.base = b.transfer ∧
  r.caseFile.date = b.date ∧ r.caseFile.facts.incident.key = key r ∧
  r.caseFile.terms.scope = .creditor ∧ r.caseFile.terms.text.rate = .fraction 10000 none ∧
  r.caseFile.terms.text.ownValid = true ∧ ready r.caseFile r.extra = true ∧
  status r.caseFile = .yes ∧
  Survival.states r.caseFile.facts.terms r.caseFile.date (some b.decision) = [.valid] ∧
  ∃ n, gross r = some n

theorem checked_iff (b r) : checked b r = true ↔ Checked b r := by
  simp only [checked,Checked,Bool.and_eq_true,beq_iff_eq,and_assoc]
  cases gross r <;> simp

def statement (r : Row) := account (paid r.caseFile) ((gross r).getD 0)

theorem single {b r} (h : Checked b r) :
    bill r.caseFile r.extra (some b.decision) Survival.standard =
      some (paid r.caseFile,.yes,[(.valid,some (statement r))]) := by
  obtain ⟨_,_,_,_,_,_,_,a,s,w,n,hg⟩ := h
  rw [bill,if_pos a,w,s]
  change some (_,_,[(Survival.Status.valid,(gross r).map _)]) = _
  rw [statement,hg]
  rfl

def expenseList (b : Book) := b.rows.bind expenses
def received (b : Book) := b.rows.bind marked
def allActs (b : Book) := b.rows.bind transfers

def verify (b : Book) :=
  b.full == Evidence.yes && !b.rows.isEmpty && b.rows.all (checked b) &&
    Many.distinct (b.rows.map key) && oneLedger (expenseList b) &&
    Many.distinct ((allActs b).map Item.uid) && Many.distinct ((allActs b).map Item.time) &&
    Trace.ordered (b.marks.map Prod.snd) &&
    b.marks.all (fun m => decide (m ∈ received b)) &&
    (received b).all (fun m => decide (m ∈ b.marks))

def Sound (b : Book) :=
  b.full = .yes ∧ b.rows ≠ [] ∧ (∀ r ∈ b.rows, Checked b r) ∧
    Many.Distinct (b.rows.map key) ∧
    Many.Distinct ((expenseList b).map Loss.id) ∧
    Many.Distinct ((expenseList b).map Loss.unit) ∧
    Many.Distinct ((allActs b).map Item.uid) ∧ Many.Distinct ((allActs b).map Item.time) ∧
    Trace.Admissible (b.marks.map Prod.snd) ∧
    (∀ m ∈ b.marks, m ∈ received b) ∧ (∀ m ∈ received b, m ∈ b.marks)

theorem verify_iff (b) : verify b = true ↔ Sound b := by
  have ne : (!b.rows.isEmpty) = true ↔ b.rows ≠ [] := by cases b.rows <;> simp [List.isEmpty]
  simp only [verify,Sound,oneLedger,Bool.and_eq_true,beq_iff_eq,ne,List.all_eq_true,
    checked_iff,Many.distinct_iff,Trace.ordered_iff,decide_eq_true_eq,and_assoc]
end Dogma.Indemnify.Dossier.Group.SaleFile.Litigation.Suits
