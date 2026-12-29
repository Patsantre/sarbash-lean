import Dogma.AgencyTriple
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace Dogma.Redress.Replacement.Repair.Postings.Triple
open Agency.Posted Agency.Ledger
open Release.Postings (Money cutMoney raw moves)

def payee (a : Books) (t : Moment) :=
  match a.supplier with | none => [] | some m => wires m t

def papers (x : Rights.Case) :=
  x.order.opening.uid ::
  ((match x.starts with | .placed => [] | .complete _ e => [e.uid]) ++
   (match x.expense with | none => [] | some e => [e.cost.invoice.uid]))

def originals (a : Books) (t : Moment) :=
  wires a.work t ++ (payee a t ++ payments t a)

def independent (x : Rights.Case) (a : Books) (t : Moment) :=
  Trace.ordered (arrange (originals a t)) &&
  ((originals a t).all fun e => decide (e.uid ∉ papers x)) &&
  EventKeys.distinct (papers x) &&
  EventKeys.distinct (a.refunds.map fun m => m.receiver.bond.key)

def Independent (x : Rights.Case) (a : Books) (t : Moment) :=
  Trace.Admissible (arrange (originals a t)) ∧
  (∀ e∈originals a t, e.uid ∉ papers x) ∧
  EventKeys.Unique (papers x) ∧ EventKeys.Unique (a.refunds.map fun m => m.receiver.bond.key)

theorem independent_iff (x a t) : independent x a t=true ↔ Independent x a t := by
  simp only [independent,Independent,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,Trace.ordered_iff,EventKeys.distinct_iff,and_assoc]

theorem noReuse (x a t) (h : Independent x a t) (e r)
    (i : e∈originals a t) (j : r∈originals a t)
    (k : e.uid=r.uid ∨ e.time=r.time) : e=r := by
  have v := (orderedSet ..).mpr i
  have u := (orderedSet ..).mpr j
  rcases k with same|same
  · exact Trace.unique_id h.1 v u same
  exact uniqueTime _ h.1 _ _ v u same

def prepare (v : Recipient.Reading) (x : Rights.Case) (a : Books) (t : Moment) :=
  let es := match a.supplier with | none => [] | some m => credits v t m
  {x with order:={x.order with c:={x.order.c with history:=wires a.work t}},
          expense:=x.expense.map fun (e : Rights.Expense) => {e with cost:={e.cost with payments:=es}}}

def sameWork (x : Rights.Case) (a : Books) (t : Moment) :=
  anchored a.work.paths t && prior x.order.c t==wires a.work t

def verify (v : Recipient.Reading) (x : Rights.Case) (a : Books) (t : Moment) :=
  sameWork x a t && invoice x a t && confirmed v x a t && independent x a t

def Accepted (v : Recipient.Reading) (x : Rights.Case) (a : Books) (t : Moment) :=
  Anchored a.work.paths t ∧ prior x.order.c t=wires a.work t ∧
    Invoice x a t ∧ Confirmed v x a t ∧ Independent x a t

theorem verified (v x a t) : verify v x a t=true ↔ Accepted v x a t := by
  simp only [verify,Accepted,sameWork,Bool.and_eq_true,beq_iff_eq,anchored_iff,
    invoice_iff,confirmed_iff,independent_iff,and_assoc]

def claim (v : Recipient.Reading) (x : Rights.Case) (a : Books) (t : Moment) :=
  scenario v a.work.receiver (known a.work.paths t) (prepare v x a t)

def review (u v x a t) :=
  if verify v x a t then
    settle u v a.work.receiver (known a.work.paths t) (prepare v x a t) a.details t else []

theorem rules (u v x a t b r) : (b,r)∈review u v x a t ↔
    Accepted v x a t ∧
    Stable v a.work.receiver (known a.work.paths t) (prepare v x a t) a.details t ∧
    x.liable.allows b=true ∧ Pay.Journal u (claim v x a t) b (Pay.before a.details t) ∧
    Pay.statement (Rights.portions u (claim v x a t) b) (Pay.before a.details t)=r := by
  cases h : verify v x a t <;> simp only [review,h,←verified] <;> simp [settlement]
  intro _; rfl

end Dogma.Redress.Replacement.Repair.Postings.Triple
