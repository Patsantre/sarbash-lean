import Dogma.GiftLedgerRights
import Dogma.IntactReceiptLaw




set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 12500
namespace Dogma.Repeat.GiftLedger.Separated
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual expense own debitOf countBy)
open ReturnBeforeExpense (Note Cash journal back table basis)
open ReturnBeforeExpense.SurplusMap
open ReturnBeforeExpense.SurplusMap.Apart.Intact (passes audit passes_iff Check)
abbrev Input := ReturnBeforeExpense.SurplusMap.Request

def known (f : Facts) (d : Dossier) (r : ReimbursementCost.Payment) :=
  if own d.book r then stamp f r == r.time else f.gift r.wire.id == .separate

def Stated (f : Facts) (d : Dossier) (r : ReimbursementCost.Payment) :=
  (own d.book r=true → stamp f r=r.time) ∧
  (own d.book r=false → f.gift r.wire.id=.separate)

theorem known_iff (f d r) : known f d r=true ↔ Stated f d r := by
  cases h : own d.book r <;> simp [known,Stated,h]

def screen (d : Dossier) (f : Facts) :=
  ReimbursementCost.verify d.terms d.events d.book && passes (audit d) &&
  externalOK d && ReturnBeforeExpense.apartFromTime d &&
  (d.book.rows.all fun r =>
    known f d r && decide (r.wire.id ∉ Pathway.mentioned d.events) &&
    decide (r.wire.id ∉ Pathway.linked d.prior.base.story.rules.link)) &&
  (d.prior.payouts.all (ReturnBeforeExpense.inJournal d)) &&
  (DerivedReturn.checkRows (DerivedReturn.slot (actual d).input) [] d.prior.payouts).isNone

def Full (d : Dossier) (f : Facts) :=
  ReimbursementCost.Verified d.terms d.events d.book ∧ Check d ∧ External d ∧
  ReturnBeforeExpense.apartFromTime d=true ∧
  (∀ r ∈ d.book.rows, Stated f d r ∧ r.wire.id ∉ Pathway.mentioned d.events ∧
    r.wire.id ∉ Pathway.linked d.prior.base.story.rules.link) ∧
  (∀ r ∈ d.prior.payouts, (journal d).filter (fun e => e.id==r.id)=[r.event] ∧
    d.prior.payouts.filter (fun e => e.id==r.id)=[r]) ∧
  DerivedReturn.checkRows (DerivedReturn.slot (actual d).input) [] d.prior.payouts=none

theorem screen_iff (d f) : screen d f=true ↔ Full d f := by
  have nn {α : Type} (v : Option α) : v.isNone=true ↔ v=none := by cases v <;> simp
  simp only [screen,Full,Bool.and_eq_true,ReimbursementCost.verify_iff,passes_iff,
    external_iff,List.all_eq_true,known_iff,decide_eq_true_eq,nn,
    ReturnBeforeExpense.inJournal,and_assoc]

theorem separateLine {d f} (h : Full d f) {r} (m : r ∈ d.book.rows) :
    booked f d.book r=own d.book r ∧
    (own d.book r=false → ReimbursementCost.funding d.book r=.gift ∧
      debitOf d.book r=0 ∧ r.debit ∈ (routing d f).book.other) := by
  have s := (h.2.2.2.2.1 r m).1.2
  cases a : own d.book r with
  | true => simp [booked,a]
  | false =>
    have e : booked f d.book r=false := by rw [booked,a,s a]; rfl
    have n : debitOf d.book r=0 := by simp [debitOf,a]
    refine ⟨e,fun _ => ⟨(ReimbursementCost.lineCost h.1 m).2.2.mp n,n,?_⟩⟩
    exact (Joint.append ..).mpr (.inr (List.mem_map.mpr
      ⟨r,List.mem_filter.mpr ⟨m,by simp [e]⟩,rfl⟩))

theorem sortRows {d f} (h : Full d f) :
    (routing d f).book.rows=d.book.rows.filter (own d.book) := by
  change d.book.rows.filter (booked f d.book)=_
  have same (xs : List ReimbursementCost.Payment) (sub : ∀ r ∈ xs, r ∈ d.book.rows) :
      xs.filter (booked f d.book)=xs.filter (own d.book) := by
    induction xs with
    | nil => rfl
    | cons r xs ih =>
      simp only [List.filter_cons,(separateLine h (sub r (.head _))).1,
        ih (fun a m => sub a (.tail _ m))]
  exact same _ (fun _ m => m)

theorem conservation {d f} (h : Full d f) (j) :
    expense (routing d f).book j=expense d.book j := by
  unfold expense
  rw [sortRows h]
  change countBy _ (debitOf d.book) _ _=_
  induction d.book.rows with
  | nil => rfl
  | cons r rs ih =>
    cases e : own d.book r <;> simp only [List.filter_cons,e,if_true,if_false,
      Bool.false_eq_true,countBy,ih]
    simp [debitOf,e]

end Dogma.Repeat.GiftLedger.Separated
