import Dogma.SeparateReview
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

namespace Dogma.AncillaryExpense
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Repeat.Immediate.SeriesLink.Inbox
open Bases (Frame Cell)
open Bundle (Rated)





structure Edge where
  core : List Pair.Cost
  last : Pair.Cost
  row : Ledger.Line
  contract : Surety.Contract
  deriving Repr, DecidableEq

def inventory (f : Frame) := Series.sources f.book f.instruction.duty

def audit (f : Frame) :=
  (inventory f).map fun j => (j,FilingReview.basis f.book.answer.principal j)


def charge (l : Ledger.Line) : Money :=
  match l.flow with
  | .cash .surety .. => l.cash
  | _ => 0

def prior (a : Model.Answer) (e : Event) :=
  a.book.entries.filter fun x => before x.event e

def charged (a : Model.Answer) (e : Event) :=
  ((prior a e).filter fun x => decide (0 < charge x)).map (fun l => l.event.id)



def clear (i : Integrated.Request) (z : Integrated.Report) (j : EventId) :=
  i.input.story.rules.reimbursements.all (fun m => m.source != j && m.payment != j) &&
  i.base.offers.all (fun o => o.source != j) &&
  i.documents.all (fun d => d.filing.source != j) &&
  i.payouts.all (fun p => p.source != j && p.settledBy != j) &&
  i.input.story.rules.link.all (fun l => l.call != j && l.policy != j && l.primary != some j) &&
  z.answer.receipts.all (fun m => m.source != j && m.payment != j) &&
  decide (z.answer.choice j = none)

def Untied (i : Integrated.Request) (z : Integrated.Report) (j : EventId) :=
  (∀ m ∈ i.input.story.rules.reimbursements, m.source ≠ j ∧ m.payment ≠ j) ∧
  (∀ o ∈ i.base.offers, o.source ≠ j) ∧
  (∀ d ∈ i.documents, d.filing.source ≠ j) ∧
  (∀ p ∈ i.payouts, p.source ≠ j ∧ p.settledBy ≠ j) ∧
  (∀ l, i.input.story.rules.link = some l → l.call ≠ j ∧ l.policy ≠ j ∧ l.primary ≠ some j) ∧
  (∀ m ∈ z.answer.receipts, m.source ≠ j ∧ m.payment ≠ j) ∧ z.answer.choice j = none

theorem clear_iff (i z j) : clear i z j = true ↔ Untied i z j := by
  cases h : i.input.story.rules.link <;>
    simp [clear,Untied,h,Option.all,List.all_eq_true,and_assoc]

inductive Stop where
  | need (ids : List EventId)
  | noExpense
  | missing (id : EventId)
  | noContract
  | wrongLine
  | boundary (priorPayments limit : Money)
  | otherCharges (ids : List EventId)
  | linked (id : EventId)
  deriving Repr, DecidableEq

def checkEdge (i : Integrated.Request) (f : Frame) (e : Edge) : Except Stop Edge :=
  let a := f.book.answer.principal
  let l := e.row
  let n := total charge (prior a l.event)
  if e.core = [] ∨ l.event.id ≠ e.last.source ∨
     Series.outlay a.book.terms.creditor f.instruction.duty l.event ≠ true ∨
     l.prior ≠ 0 ∨ charge l ≠ l.amount ∨ l.amount = 0 then .error .wrongLine
  else if n ≠ e.contract.limit then .error (.boundary n e.contract.limit)
  else if charged a l.event ≠ e.core.map Pair.Cost.source then .error (.otherCharges (charged a l.event))
  else if clear i f.book e.last.source then .ok e else .error (.linked e.last.source)

def Boundary (i : Integrated.Request) (f : Frame) (e : Edge) :=
  let a := f.book.answer.principal
  e.core ≠ [] ∧ e.row.event.id = e.last.source ∧
  Series.outlay a.book.terms.creditor f.instruction.duty e.row.event = true ∧
  e.row.prior = 0 ∧ charge e.row = e.row.amount ∧ e.row.amount ≠ 0 ∧
  total charge (prior a e.row.event) = e.contract.limit ∧
  charged a e.row.event = e.core.map Pair.Cost.source ∧ Untied i f.book e.last.source

theorem check_iff (i f e t) :
    checkEdge i f e = .ok t ↔ Boundary i f e ∧ e = t := by
  have gate (p : Prop) [Decidable p] (err : Stop) (a : Except Stop Edge) :
      (if p then .error err else a) = .ok t ↔ ¬p ∧ a = .ok t := by
    split <;> simp_all
  have ok (b : Bool) (err : Stop) :
      (if b then Except.ok e else .error err) = .ok t ↔ b = true ∧ e = t := by
    cases b <;> simp
  simp only [checkEdge,Boundary,gate,ok,clear_iff,not_or,and_assoc]
  simp [and_assoc]

def locate (i : Integrated.Request) (f : Frame) (q : Question) : Except Stop Edge :=
  if q.costs.map Pair.Cost.source ≠ inventory f then .error (.need (inventory f))
  else match q.costs.reverse with
  | [] => .error .noExpense
  | c :: cs =>
    let a := f.book.answer.principal
    match a.book.lookup c.source, a.security.contract with
    | none, _ => .error (.missing c.source)
    | _, none => .error .noContract
    | some l, some k => checkEdge i f ⟨cs.reverse,c,l,k⟩

def Located (i : Integrated.Request) (f : Frame) (q : Question) (e : Edge) :=
  let a := f.book.answer.principal
  q.costs.map Pair.Cost.source = inventory f ∧ q.costs = e.core ++ [e.last] ∧
  a.book.lookup e.last.source = some e.row ∧ a.security.contract = some e.contract ∧
  Boundary i f e

theorem locate_iff (i f q e) : locate i f q = .ok e ↔ Located i f q e := by
  constructor
  · intro h
    unfold locate at h
    split at h
    · contradiction
    next ids =>
      split at h
      · contradiction
      next c cs rev =>
        dsimp only at h
        split at h <;> try contradiction
        next l k row con =>
          obtain ⟨b,rfl⟩ := (check_iff ..).mp h
          refine ⟨Classical.byContradiction ids,?_,row,con,b⟩
          simpa using congrArg List.reverse rev
  · rintro ⟨ids,eq,row,con,b⟩
    rw [locate,if_neg (not_not_intro ids),eq]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,List.reverse_reverse,row,con]
    exact (check_iff ..).mpr ⟨b,rfl⟩



theorem noRoom {i f q e} (h : Located i f q e) (n : Money) (pos : 0 < n) :
    ¬ n + total charge (prior f.book.answer.principal e.row.event) ≤ e.contract.limit := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,eq,_⟩ := h
  rw [eq]
  exact Nat.not_le.mpr (Nat.lt_add_of_pos_left pos)

theorem outside {i f q e} (h : Located i f q e) :
    FilingReview.basis f.book.answer.principal e.last.source =
      .ineligible e.row.event .outsideScope := by
  have hold := h
  obtain ⟨_,_,row,con,_,_,_,_,_,nz,_⟩ := hold
  have deny := noRoom h e.row.amount (Nat.pos_of_ne_zero nz)
  have out : repeatScope f.book.answer.principal e.row = false := by
    cases r : e.row.event.fact <;> simp only [repeatScope,con,r]
    all_goals try rfl
    simp only [Ledger.Line.amount,r] at deny
    apply Bool.eq_false_iff.mpr
    intro p
    exact deny (of_decide_eq_true ((Bool.and_eq_true ..).mp p).2)
  simp [FilingReview.basis,candidate,row,out]

end Dogma.AncillaryExpense
