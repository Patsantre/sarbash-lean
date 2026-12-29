import Dogma.SeriesKeys
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Repeat.Slice.Resolution.Next
open Life Life.Ledger Revision Integrated Common Series Series.Dates




structure Transfer where
  id : EventId
  order : Nat
  debt : DebtId
  payer : Person
  recipient : Person
  debtor : Person
  amount : Money
  source : EventId
  way : Path
  deriving Repr, DecidableEq

structure Batch where
  day : Day
  transfers : List Transfer
  deriving Repr, DecidableEq

def Transfer.entry (x : Transfer) (d : Day) : Event :=
  ⟨x.id,x.debt,d,x.order,.paid x.payer x.recipient x.debtor x.amount⟩
def Transfer.mark (x : Transfer) : Model.Recourse := ⟨x.id,x.source,x.way⟩
def Batch.events (b : Batch) := b.transfers.map fun x => x.entry b.day
def Batch.marks (b : Batch) := b.transfers.map Transfer.mark

def extend (i : Integrated.Request) (b : Batch) :=
  let s := i.base.story
  let r := {s.rules with reimbursements:=s.rules.reimbursements++b.marks}
  let x := {s.raw with asOf:=b.day,events:=s.raw.events++b.events}
  let a := {s with raw:=x,rules:=r,through:=some (max b.day (s.through.getD 0))}
  {i with base:={i.base with story:=a}}

def appended (q : Request) (b : Batch) : Request :=
  {q with atDays:={q.atDays with source:=extend q.atDays.source b}}

theorem changes (q : Request) (b : Batch) :
    let i := q.atDays
    let j := (appended q b).atDays
    Calendar.last j=b.day ∧ Calendar.ledger j=Calendar.ledger i++b.events ∧
    j.source.input.story.rules.reimbursements=i.source.input.story.rules.reimbursements++b.marks ∧
    j.source.documents=i.source.documents ∧ j.source.payouts=i.source.payouts ∧
    j.source.base.offers=i.source.base.offers ∧ j.file=i.file ∧ j.offers=i.offers ∧
    j.first=i.first ∧ Life.Model.observed j.source.input.story=true := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  change decide (b.day≤max b.day (q.atDays.source.base.story.through.getD 0))=true
  exact decide_eq_true (Nat.le_max_left ..)




def afterAll (i : Calendar.Input) (b : Batch) :=
  (i.source.payouts.all fun r => decide (r.day≤Calendar.last i) &&
    b.transfers.all fun x => x.id != r.id && before r.event (x.entry b.day)) &&
  (i.source.documents.all fun d => decide (d.filing.day≤Calendar.last i) &&
    b.transfers.all fun x => decide (d.filing.day<b.day ∨
      d.filing.day=b.day ∧ d.filing.order<x.order))

def Later (i : Calendar.Input) (b : Batch) :=
  (∀ r ∈ i.source.payouts, r.day≤Calendar.last i ∧
    ∀ x ∈ b.transfers, x.id≠r.id ∧ before r.event (x.entry b.day)=true) ∧
  (∀ d ∈ i.source.documents, d.filing.day≤Calendar.last i ∧
    ∀ x ∈ b.transfers, d.filing.day<b.day ∨ d.filing.day=b.day ∧ d.filing.order<x.order)

theorem afterAll_iff (i b) : afterAll i b=true ↔ Later i b := by
  simp only [afterAll,Later,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,bne_iff_ne]

def acceptable (i : Calendar.Input) (p : Path) (b : Batch) :=
  !b.transfers.isEmpty && decide (Calendar.last i≤b.day) &&
  (Calendar.ledger i).all (fun e => decide (e.day≤Calendar.last i)) &&
  afterAll i b && b.transfers.all fun x => decide (0<x.amount) && x.way==p &&
    decide (x.source ∈ i.file.costs.map Pair.Cost.source) &&
    preserved i x.id && (Calendar.ledger i).all fun e => x.id != e.id && before e (x.entry b.day)

def Fresh (i : Calendar.Input) (p : Path) (b : Batch) :=
  b.transfers≠[] ∧ Calendar.last i≤b.day ∧
  (∀ e ∈ Calendar.ledger i, e.day≤Calendar.last i) ∧
  Later i b ∧ ∀ x ∈ b.transfers, 0<x.amount ∧ x.way=p ∧ x.source ∈ i.file.costs.map Pair.Cost.source ∧
    Unused i x.id ∧ ∀ e ∈ Calendar.ledger i, x.id≠e.id ∧ before e (x.entry b.day)=true

theorem acceptable_iff (i p b) : acceptable i p b=true ↔ Fresh i p b := by
  have good (xs : List Transfer) : (!xs.isEmpty)=true ↔ xs≠[] := by cases xs <;> simp [List.isEmpty]
  simp only [acceptable,Fresh,Bool.and_eq_true,afterAll_iff,preserved_iff,good,List.all_eq_true,decide_eq_true_eq,
    beq_iff_eq,bne_iff_ne,and_assoc]

def Batch.forSource (b : Batch) (k : EventId) := b.transfers.filter fun x => x.source==k
def Batch.credit (b : Batch) (k : EventId) :=
  ((b.forSource k).map Transfer.amount).foldr Nat.add 0

def matchesParty (x : Transfer) (a : Series.Entry) :=
  let h := a.history
  x.source==origin a && x.debt==h.e.second.debt && x.recipient==h.e.claim.holder &&
  x.debtor==h.e.claim.debtor &&
  ((x.way== .refund && x.payer==h.file.creditor) ||
    (x.way== .repeatRegress && x.payer==h.e.claim.debtor))

def Linked (x : Transfer) (a : Series.Entry) :=
  let h := a.history
  x.source=origin a ∧ x.debt=h.e.second.debt ∧ x.recipient=h.e.claim.holder ∧
  x.debtor=h.e.claim.debtor ∧
  ((x.way=.refund ∧ x.payer=h.file.creditor) ∨
    (x.way=.repeatRegress ∧ x.payer=h.e.claim.debtor))

theorem linked_iff (x a) : matchesParty x a=true ↔ Linked x a := by
  simp [matchesParty,Linked,and_assoc]

end Dogma.Repeat.Slice.Resolution.Next
