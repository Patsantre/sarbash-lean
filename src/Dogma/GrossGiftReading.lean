import Dogma.GrossGiftCheck
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 18000
namespace Dogma.Repeat.GiftLedger.Separated.Gross
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost
open ReturnBeforeExpense (Note Cash journal back table basis)
open ReturnBeforeExpense.SurplusMap
open ReturnBeforeExpense.SurplusMap.Apart.Intact (passes audit passes_iff Check)

open ReturnBeforeExpense.TwoReturns (main priorMarks)

def Consistent (i : Input) (f : Facts) (z : Integrated.Report) (v : Variant) :=
  Full i.file f ∧ Valid (plan i f) z v



def read (i : Input) (f : Facts) : Output :=
  {GiftTiming.read i f with
    audited:=test i.file f
    conditional:=if test i.file f then (ReturnBeforeExpense.SurplusMap.inspect (plan i f)).conditional else []}

theorem original (i f) :
    (read i f).original=i ∧ (read i f).events=journal i.file ∧
    (read i f).raw=Integrated.evaluate (actual i.file) strict ∧
    (read i f).direct=(GiftTiming.read i f).direct ∧
    ((read i f).audited=true ↔ Full i.file f) ∧
    (plan i f).file.prior=i.file.prior ∧ (plan i f).file.question=i.file.question ∧
    (plan i f).notes=i.notes := ⟨rfl,rfl,rfl,rfl,test_iff ..,rfl,rfl,rfl⟩

theorem unchanged {i : Input} {f} (h : GiftTiming.Full i.file f) :
    read i f=GiftTiming.read i f := by
  have a := (test_iff ..).mpr (keeps h)
  have b := (GiftTiming.screen_iff ..).mpr h
  simp only [read,GiftTiming.read,a,b]

theorem conditional (i f a) : a ∈ (read i f).conditional ↔
    ∃ z v, Consistent i f z v ∧ display (plan i f).file z v=a := by
  simp only [read,Consistent,←test_iff]
  cases test i.file f <;> simp [conditional_iff]

theorem joint (i f bs j a k n r) :
    (∃ y ∈ (read i f).conditional, y.own=bs ∧
      ∃ x ∈ y.entries, x.source=j ∧ x.decision=.due a k n r) ↔
    ∃ z v, Consistent i f z v ∧ VectorLaw (plan i f).file (lots (plan i f).file z) bs ∧
      ∃ x ∈ (v.result (plan i f).file).items, x.event.source=j ∧
        ReturnBeforeExpense.SurplusMap.Right (plan i f).file v x a k n r := by
  cases h : test i.file f
  · simp [read,h,Consistent,←test_iff]
  · simp only [read,h,if_true,Consistent,←test_iff,true_and]
    exact joint_iff ..

variable {i : Input} {f : Facts} {z : Integrated.Report} {v : Variant}

theorem outlay (h : Consistent i f z v) {x : ReturnBeforeExpense.Item}
    (m : x ∈ (v.result (plan i f).file).items) :
    x.event.received=expense i.file.book x.event.source := by
  rw [←(counts h.1 x.event.source).2]
  cases v with
  | ordinary w =>
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
    exact (costs h.2 j).2.2
  | paired e =>
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
    have same := ReturnBeforeExpense.PaperTotal.unchangedMoney (plan i f).file e y
    rw [same.1,same.2.2.1]
    exact (costs h.2 j).2.2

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

theorem oneHistory (h : Consistent i f z v) :
    ∃ π, Integrated.evaluate (main (plan i f).file) strict=.ok z ∧
      PlanCheck.Compatible z.answer π ∧ PlanCheck.Across (main (plan i f).file).input z.answer π ∧
      v.base.plan.course≠[] ∧
      v.base.plan.course.map Series.origin=Series.sources z v.base.duty.duty ∧
      ∀ a ∈ v.base.plan.course, ∀ b ∈ v.base.plan.course, Series.origin a≠Series.origin b →
        ∀ m ∈ a.history.actual.payments, ∀ n ∈ b.history.actual.payments,
          m.payment≠n.payment ∧ (i.file.question.unit=.together → m.path=n.path) :=
  ReturnBeforeExpense.SurplusMap.onePlan h.2

theorem collision (h : ¬ Check i.file) : (read i f).conditional=[] := by
  have a : test i.file f=false :=
    Bool.eq_false_iff.mpr (fun k => h ((test_iff ..).mp k).2.1)
  simp [read,a]

end Dogma.Repeat.GiftLedger.Separated.Gross
