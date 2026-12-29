import Dogma.GiftTiming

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

open ReturnBeforeExpense.TwoReturns (main priorMarks)

def screen (d : Dossier) (f : Facts) :=
  ReimbursementCost.verify d.terms d.events d.book && passes (audit d) &&
  externalOK d && (ReturnBeforeExpense.apartFromTime d || extra d f) &&
  (d.book.rows.all fun r =>
    known f d r && decide (r.wire.id ∉ Pathway.mentioned d.events) &&
    decide (r.wire.id ∉ Pathway.linked d.prior.base.story.rules.link)) &&
  (d.prior.payouts.all (ReturnBeforeExpense.inJournal d)) &&
  (DerivedReturn.checkRows (DerivedReturn.slot (actual d).input) [] d.prior.payouts).isNone

def Full (d : Dossier) (f : Facts) :=
  ReimbursementCost.Verified d.terms d.events d.book ∧ Check d ∧ External d ∧
  (ReturnBeforeExpense.apartFromTime d=true ∨ Extra d f) ∧
  (∀ r ∈ d.book.rows, Stated f d r ∧ r.wire.id ∉ Pathway.mentioned d.events ∧
    r.wire.id ∉ Pathway.linked d.prior.base.story.rules.link) ∧
  (∀ r ∈ d.prior.payouts, (journal d).filter (fun e => e.id==r.id)=[r.event] ∧
    d.prior.payouts.filter (fun e => e.id==r.id)=[r]) ∧
  DerivedReturn.checkRows (DerivedReturn.slot (actual d).input) [] d.prior.payouts=none

theorem screen_iff (d f) : screen d f=true ↔ Full d f := by
  have nn {α : Type} (v : Option α) : v.isNone=true ↔ v=none := by cases v <;> simp
  simp only [screen,Full,Bool.and_eq_true,ReimbursementCost.verify_iff,passes_iff,
    Bool.or_eq_true,extra_iff,external_iff,List.all_eq_true,known_iff,decide_eq_true_eq,nn,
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


theorem maintains {d f} (h : Separated.Full d f) : Full d f :=
  ⟨h.1,h.2.1,h.2.2.1,.inl h.2.2.2.1,h.2.2.2.2⟩

theorem onlyChange {d f} (h : Full d f) (n : ¬ Separated.Full d f) : Extra d f :=
  h.2.2.2.1.resolve_left fun w => n ⟨h.1,h.2.1,h.2.2.1,w,h.2.2.2.2⟩

def Consistent (i : Input) (f : Facts) (z : Integrated.Report) (v : Variant) :=
  Full i.file f ∧ Valid (plan i f) z v


def read (i : Input) (f : Facts) : Output :=
  let d := i.file
  let raw := Integrated.evaluate (actual d) strict
  let ok := screen d f
  let byRole := if ok then (ReturnBeforeExpense.SurplusMap.inspect (plan i f)).conditional else []
  ⟨i,journal d,raw,ok,byRole,if exactRows d then
    match raw with | .ok _ => byRole | .error _ => [] else []⟩

theorem trace (i f) :
    (read i f).original=i ∧ (read i f).events=journal i.file ∧
    (read i f).raw=Integrated.evaluate (actual i.file) strict ∧
    ((read i f).audited=true ↔ Full i.file f) ∧
    (plan i f).file.prior=i.file.prior ∧ (plan i f).file.events=i.file.events ∧
    (plan i f).notes=i.notes ∧ (plan i f).file.question=i.file.question :=
  ⟨rfl,rfl,rfl,screen_iff ..,rfl,rfl,rfl,rfl⟩

theorem conditional (i f a) : a ∈ (read i f).conditional ↔
    ∃ z v, Consistent i f z v ∧ display (plan i f).file z v=a := by
  simp only [read,Consistent,←screen_iff]
  cases screen i.file f <;> simp [conditional_iff]

theorem direct_iff (i f a) : a ∈ (read i f).direct ↔
    Direct i.file ∧ (∃ y, Integrated.Recorded (actual i.file) y ∧ y.passes strict=true) ∧
      a ∈ (read i f).conditional := by
  simp only [←exactRows_iff,←Integrated.graph]
  cases g : Integrated.evaluate (actual i.file) strict <;>
    cases e : exactRows i.file <;> simp [read,g,e]

theorem joint (i f bs j a k n r) :
    (∃ y ∈ (read i f).conditional, y.own=bs ∧
      ∃ x ∈ y.entries, x.source=j ∧ x.decision=.due a k n r) ↔
    ∃ z v, Consistent i f z v ∧ VectorLaw (plan i f).file (lots (plan i f).file z) bs ∧
      ∃ x ∈ (v.result (plan i f).file).items, x.event.source=j ∧
        ReturnBeforeExpense.SurplusMap.Right (plan i f).file v x a k n r := by
  cases h : screen i.file f
  · simp [read,h,Consistent,←screen_iff]
  · simp only [read,h,if_true,Consistent,←screen_iff,true_and]
    exact joint_iff ..

theorem singlePlan {i f z v} (h : Consistent i f z v) :
    ∃ π, Integrated.evaluate (main (plan i f).file) strict=.ok z ∧
      PlanCheck.Compatible z.answer π ∧ PlanCheck.Across (main (plan i f).file).input z.answer π ∧
      v.base.plan.course≠[] ∧
      v.base.plan.course.map Series.origin=Series.sources z v.base.duty.duty ∧
      ∀ a ∈ v.base.plan.course, ∀ b ∈ v.base.plan.course, Series.origin a≠Series.origin b →
        ∀ m ∈ a.history.actual.payments, ∀ n ∈ b.history.actual.payments,
          m.payment≠n.payment ∧ (i.file.question.unit=.together → m.path=n.path) :=
  ReturnBeforeExpense.SurplusMap.onePlan h.2



theorem previous {i f z v} (h : Separated.Consistent i f z v) :
    Consistent i f z v := ⟨maintains h.1,h.2⟩

theorem failsAtOriginalTime {i : Input} {f} (h : ¬ Check i.file) :
    (read i f).conditional=[] := by
  have a : screen i.file f=false := Bool.eq_false_iff.mpr
    (fun k => h ((screen_iff ..).mp k).2.1)
  simp [read,a]

end Dogma.Repeat.GiftLedger.Separated.GiftTiming
