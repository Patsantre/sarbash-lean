import Dogma.GiftTimingProof
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 12500
namespace Dogma.Repeat.GiftLedger.Separated.GiftTiming
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual expense own debitOf countBy)
open ReturnBeforeExpense (Note Cash journal back table basis)
open ReturnBeforeExpense.SurplusMap
open ReturnBeforeExpense.SurplusMap.Apart.Intact (passes audit passes_iff Check)
open ReimbursementCost (role comparison)


open ReturnBeforeExpense.TwoReturns (priorMarks)
variable {i : Input} {f : Facts} {z : Integrated.Report} {v : Variant}



theorem outlay (h : Consistent i f z v) {x : ReturnBeforeExpense.Item}
    (m : x ∈ (v.result (plan i f).file).items) :
    x.event.received=expense i.file.book x.event.source := by
  rw [←conservation h.1 x.event.source]
  cases v with
  | ordinary w =>
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
    exact (costs h.2 j).2.2
  | paired e =>
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
    have same := ReturnBeforeExpense.PaperTotal.unchangedMoney (plan i f).file e y
    rw [same.1,same.2.2.1]
    exact (costs h.2 j).2.2

theorem refunds (h : Consistent i f z v) {pre tail : List Cash} {r : Cash}
    (cut : i.file.prior.payouts=pre++r::tail) :
    (journal i.file).filter (fun e => e.id==r.id)=[r.event] ∧
    i.file.prior.payouts.filter (fun p => p.id==r.id)=[r] ∧
    (∀ m ∈ priorMarks i.file, r.id≠m.payment ∧ r.source≠m.source) ∧
    (i.mode=.settled → ReturnBeforeExpense.PaperTotal.Closed (plan i f).file r) ∧
    (ReturnBeforeExpense.RowLaw (plan i f).file i.notes v.base pre r ∨
      ∃ x, v=.paired x ∧ r.source=x.award.source ∧
        ReturnBeforeExpense.PaperTotal.Target (plan i f).file i.notes x.base x.entry x.award pre r) := by
  have j : r ∈ i.file.prior.payouts := by rw [cut]; exact List.mem_append_of_mem_right _ (.head _)
  obtain ⟨a,b⟩ := h.1.2.2.2.2.2.1 r j
  exact ⟨a,b,(everyDerived h.2 (pre:=pre) (tail:=tail) (r:=r) cut).2.2⟩

def permits (i : Input) (f : Facts) (rule : Inbox.Only.Rule) (ps : List Inbox.Only.Part) :=
  (read i f).conditional.any fun a => Inbox.Only.together rule a.result ps

theorem permits_iff (i f rule ps) :
    permits i f rule ps=true ↔ ∃ z v, Consistent i f z v ∧
      Inbox.Only.together rule (v.result (plan i f).file) ps=true := by
  simp only [permits,List.any_eq_true,conditional]
  constructor
  · rintro ⟨y,⟨z,v,h,rfl⟩,a⟩
    exact ⟨z,v,h,a⟩
  · rintro ⟨z,v,h,a⟩
    exact ⟨_,⟨z,v,h,rfl⟩,a⟩

theorem noDouble {rule ps} (ok : permits i f rule ps=true) :
    ∃ z v, Consistent i f z v ∧
    ∀ p ∈ ps, p.what=.restitution ∧ ∃ x ∈ (v.result (plan i f).file).items,
      x.event.source=p.origin ∧ back i.file p.origin + Inbox.Only.total p.origin ps ≤ x.expense ∧
      p.origin ∉ ids (plan i f).file z := by
  obtain ⟨z,v,h,k⟩ := (permits_iff ..).mp ok
  exact ⟨z,v,h,fun _ m => noPooling h.2 k m⟩

theorem giftUnknown {r : ReimbursementCost.Payment} (m : r ∈ i.file.book.rows)
    (other : own i.file.book r=false) (u : f.gift r.wire.id ≠ .separate) :
    (read i f).conditional=[] ∧ (read i f).direct=[] := by
  have c : screen i.file f=false := by
    apply Bool.eq_false_iff.mpr
    intro a
    exact u ((((screen_iff ..).mp a).2.2.2.2.1 r m).1.2 other)
  have q : exactRows i.file=false := by
    apply Bool.eq_false_iff.mpr
    intro a
    exact Bool.false_ne_true (other.symm.trans (((exactRows_iff ..).mp a) r m).1)
  simp [read,c,q]


end Dogma.Repeat.GiftLedger.Separated.GiftTiming
