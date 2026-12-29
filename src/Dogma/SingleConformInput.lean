import Dogma.SingleConformDelivery
import Dogma.OutsideRole





set_option autoImplicit false
namespace Dogma.SingleConform
open Standard Standard.Conform Quality

structure Result where
  fact : Evidence
  possible : Evidence
  deriving Repr, DecidableEq

def report (v : Fallback) (o : Order) (first : Moment) (e : Event) : Result :=
  ⟨check v o first e,compatible v o first⟩

def inScope (o : Order) (cut : Moment) (e : Event) :=
  o.claim.conduct == .doAct && o.claim.debtor != o.claim.creditor &&
  decide (0 < o.claim.units) && e.act.deal == o.claim.deal &&
  e.act.what.forKey == o.claim.key && e.act.time.through cut

def Belongs (o : Order) (cut : Moment) (e : Event) :=
  o.claim.conduct = .doAct ∧ o.claim.debtor ≠ o.claim.creditor ∧
  0 < o.claim.units ∧ e.act.deal = o.claim.deal ∧
  e.act.what.forKey = o.claim.key ∧ e.act.time.through cut = true

def observe (v : Fallback) (o : Order) (first cut : Moment) (attempt : Option Event) :=
  attempt.bind fun e => if inScope o cut e then some (report v o first e) else none

theorem observe_iff (v o first cut attempt z) : observe v o first cut attempt = some z ↔
    ∃ e, attempt = some e ∧ Belongs o cut e ∧ report v o first e = z := by
  have valid (e) : inScope o cut e = true ↔ Belongs o cut e := by
    simp [inScope,Belongs,and_assoc]
  cases attempt with
  | none => simp [observe]
  | some e =>
    by_cases p : Belongs o cut e <;> simp [observe,valid,p]

theorem observed_no (v o first cut attempt) :
    (observe v o first cut attempt).map Result.fact = some .no ↔
      ∃ e, attempt = some e ∧ Belongs o cut e ∧ Deviation v o first e := by
  change (Result.fact <$> observe v o first cut attempt) = some .no ↔ _
  rw [Option.map_eq_some]
  simp only [observe_iff,← check_no]
  constructor
  · rintro ⟨_,⟨e,h,k,rfl⟩,p⟩
    exact ⟨e,h,k,p⟩
  · rintro ⟨e,h,k,p⟩
    exact ⟨_,⟨e,h,k,rfl⟩,p⟩

theorem observed_qualified (v o first cut attempt) :
    observe v o first cut attempt = some ⟨.no,.yes⟩ ↔
      ∃ e, attempt = some e ∧ Belongs o cut e ∧ Deviation v o first e ∧
        ∃ b, check v o first b = .yes := by
  simp only [observe_iff,report,Result.mk.injEq,check_no,compatible_iff]

namespace Cash
open Revision Foundations



structure Extra where
  openingId : Key
  opened : Moment
  paymentId : Key
  currency : Nat
  first : Moment
  due : Moment
  requirements : List Rule
  place : Nat

def order (t : Life.Terms) (s : Extra) : Order :=
  ⟨⟨t.debt,t.debt,s.openingId,.agreement,t.original,t.creditor,.doAct,
    .money s.currency,t.principal⟩,s.due,s.requirements⟩

def event (x : Item Remittance) (s : Extra) : Event :=
  ⟨⟨x.uid,x.deal,x.time,⟨x.deal,x.what.payer,x.what.payee,.money s.currency,x.what.amount⟩⟩,
    s.place,true⟩

def sameTape (q : Integrated.Request) (s : Extra) (x : Item Remittance) :=
  let h := q.input.story.raw
  x.uid == s.paymentId && x.deal == h.terms.debt &&
  x.what.forWhom == h.terms.original && x.what.payer == h.terms.original &&
  x.what.payee == h.terms.creditor && h.terms.original != h.terms.creditor &&
  decide (0 < h.terms.principal) && s.openingId != x.uid && s.opened.earlier x.time &&
  decide (x.time.day ≤ h.asOf) &&
  h.events == [OutsideRole.opening q s.opened s.openingId,toLedger x]

def Same (q : Integrated.Request) (s : Extra) (x : Item Remittance) :=
  let h := q.input.story.raw
  x.uid = s.paymentId ∧ x.deal = h.terms.debt ∧
  x.what.forWhom = h.terms.original ∧ x.what.payer = h.terms.original ∧
  x.what.payee = h.terms.creditor ∧ h.terms.original ≠ h.terms.creditor ∧
  0 < h.terms.principal ∧ s.openingId ≠ x.uid ∧ s.opened.earlier x.time = true ∧
  x.time.day ≤ h.asOf ∧
  h.events = [OutsideRole.opening q s.opened s.openingId,toLedger x]

theorem matches_iff (q s x) : sameTape q s x = true ↔ Same q s x := by
  simp [sameTape,Same,and_assoc]

def run (q : Integrated.Request) (p : Integrated.Policy) (v : Fallback) (s : Extra) :=
  (Integrated.evaluate q p).map fun z =>
    match money z.history with
    | [x] => if sameTape q s x then some (report v (order q.input.story.raw.terms s)
                s.first (event x s)) else none
    | _ => none

theorem error_iff (q p v s u) :
    run q p v s = .error u ↔ Integrated.evaluate q p = .error u := by
  unfold run
  cases Integrated.evaluate q p <;> simp [Except.map]

theorem run_iff (q p v s a) : run q p v s = .ok (some a) ↔
    ∃ z, Integrated.Recorded q z ∧ z.passes p = true ∧ ∃ x,
      money z.history = [x] ∧ Same q s x ∧
      report v (order q.input.story.raw.terms s) s.first (event x s) = a := by
  have graph (z) : Integrated.Recorded q z ∧ z.passes p = true ↔
      Integrated.evaluate q p = .ok z := Integrated.graph.symm
  simp only [← and_assoc,graph]
  unfold run
  cases Integrated.evaluate q p with
  | error => simp [Except.map]
  | ok z =>
    simp [Except.map,and_assoc]
    cases h : money z.history with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => by_cases m : Same q s x <;> simp [h,matches_iff,m]
      | cons => simp [h]

theorem run_no_iff (q p v s) :
    (∃ b, run q p v s = .ok (some ⟨.no,b⟩)) ↔
    ∃ z, Integrated.Recorded q z ∧ z.passes p = true ∧ ∃ x,
      money z.history = [x] ∧ Same q s x ∧
      Deviation v (order q.input.story.raw.terms s) s.first (event x s) := by
  simp only [run_iff,report,Result.mk.injEq,check_no]
  constructor
  · rintro ⟨_,z,h,k,x,f,g,d,_⟩
    exact ⟨z,h,k,x,f,g,d⟩
  · rintro ⟨z,h,k,x,f,g,d⟩
    exact ⟨_,z,h,k,x,f,g,d,rfl⟩

end Cash
end Dogma.SingleConform
