import Dogma.GrossGift
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 18000
namespace Dogma.Repeat.GiftLedger.Separated.Gross
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost
open ReturnBeforeExpense (Note Cash journal back table basis)
open ReturnBeforeExpense.SurplusMap
open ReturnBeforeExpense.SurplusMap.Apart.Intact (passes audit passes_iff Check)

open ReimbursementCost (Dossier actual expense own debitOf countBy)




def extra (d : Dossier) (f : Facts) :=
  d.book.rows.any (fun r => !own d.book r) && GiftTiming.screen (routing d f) f
def test (d : Dossier) (f : Facts) :=
  linked d.terms d.events d.book && passes (audit d) &&
  externalOK d && (GiftTiming.screen d f || extra d f) &&
  (d.book.rows.all fun r =>
    known f d r && decide (r.wire.id ∉ Pathway.mentioned d.events) &&
    decide (r.wire.id ∉ Pathway.linked d.prior.base.story.rules.link)) &&
  (d.prior.payouts.all (ReturnBeforeExpense.inJournal d)) &&
  (DerivedReturn.checkRows (DerivedReturn.slot (actual d).input) [] d.prior.payouts).isNone

def Full (d : Dossier) (f : Facts) :=
  Linked d.terms d.events d.book ∧ Check d ∧ External d ∧
  (GiftTiming.Full d f ∨
    (∃ r ∈ d.book.rows, own d.book r=false) ∧ GiftTiming.Full (routing d f) f) ∧
  (∀ r ∈ d.book.rows, Stated f d r ∧ r.wire.id ∉ Pathway.mentioned d.events ∧
    r.wire.id ∉ Pathway.linked d.prior.base.story.rules.link) ∧
  (∀ r ∈ d.prior.payouts, (journal d).filter (fun e => e.id==r.id)=[r.event] ∧
    d.prior.payouts.filter (fun e => e.id==r.id)=[r]) ∧
  DerivedReturn.checkRows (DerivedReturn.slot (actual d).input) [] d.prior.payouts=none

theorem test_iff (d f) : test d f=true ↔ Full d f := by
  have nn {α : Type} (v : Option α) : v.isNone=true ↔ v=none := by cases v <;> simp
  have neg (b : Bool) : (!b)=true ↔ b=false := by cases b <;> decide
  simp only [test,Full,Bool.and_eq_true,linked_iff,passes_iff,
    Bool.or_eq_true,extra,GiftTiming.screen_iff,List.any_eq_true,neg,
    external_iff,List.all_eq_true,known_iff,decide_eq_true_eq,nn,
    ReturnBeforeExpense.inJournal,and_assoc]

theorem keeps {d f} (h : GiftTiming.Full d f) : Full d f :=
  ⟨keepsOld h.1,h.2.1,h.2.2.1,.inl h,h.2.2.2.2⟩

theorem changeOnly {d f} (h : Full d f) (k : ¬ GiftTiming.Full d f) :
    (∃ r ∈ d.book.rows, own d.book r=false) ∧ GiftTiming.Full (routing d f) f :=
  h.2.2.2.1.resolve_left k

theorem guard {d f} (h : Full d f) {r} (m : r ∈ d.book.rows) :
    booked f d.book r = own d.book r ∧
    (own d.book r=false →
      f.gift r.wire.id=.separate ∧ debitOf d.book r=0 ∧
      r.debit ∈ (routing d f).book.other ∧
      ∃ l ∈ d.book.lots, Backed r.debit l ∧ spent l.id d.book.debits ≤ l.amount ∧
      l.owner=r.wire.payer ∧ l.owner≠r.wire.debtor ∧
      ∃ p ∈ d.book.papers, Mandate r l p ∧ p.kind=.donation) := by
  have s := (h.2.2.2.2.1 r m).1.2
  cases a : own d.book r with
  | true => simp [booked,a]
  | false =>
    have e : booked f d.book r=false := by rw [booked,a,s a]; rfl
    refine ⟨e,fun _ => ⟨s a,by simp [debitOf,a],?_,separateSource h.1 m a⟩⟩
    exact (Joint.append ..).mpr (.inr (List.mem_map.mpr
      ⟨r,List.mem_filter.mpr ⟨m,by simp [e]⟩,rfl⟩))

theorem counts {d f} (h : Full d f) (j) :
    received j (routing d f).book.rows = expense d.book j ∧
    expense (routing d f).book j = expense d.book j := by
  have same (xs : List ReimbursementCost.Payment) (sub : ∀ r ∈ xs, r ∈ d.book.rows) :
      xs.filter (booked f d.book)=xs.filter (own d.book) := by
    induction xs with
    | nil => rfl
    | cons r xs ih =>
      simp only [List.filter_cons,(guard h (sub r (.head _))).1,
        ih (fun a m => sub a (.tail _ m))]
  have a : (routing d f).book.rows=d.book.rows.filter (own d.book) :=
    same _ (fun _ m => m)
  unfold expense received
  rw [a]
  change _ ∧ countBy _ (debitOf d.book) _ _=_
  induction d.book.rows with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    cases e : own d.book r <;> simp only [List.filter_cons,e,if_true,if_false,
      Bool.false_eq_true,countBy,ih.1,ih.2]
    all_goals simp [debitOf,e]

end Dogma.Repeat.GiftLedger.Separated.Gross
