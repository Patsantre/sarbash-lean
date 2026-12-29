import Dogma.SeparatedGift
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 12500
namespace Dogma.Repeat.GiftLedger.Separated
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual expense own debitOf countBy)
open ReturnBeforeExpense (Note Cash journal back table basis)
open ReturnBeforeExpense.SurplusMap
open ReturnBeforeExpense.SurplusMap.Apart.Intact (passes audit passes_iff Check)

open ReimbursementCost (role comparison)
open ReturnBeforeExpense.TwoReturns (main)

def plan (i : Input) (f : Facts) : Input := {i with file:=routing i.file f}

def exactRows (d : Dossier) :=
  d.book.rows.all fun r => own d.book r && r.wire==role r

def Direct (d : Dossier) :=
  ∀ r ∈ d.book.rows, own d.book r=true ∧ r.wire=role r

theorem exactRows_iff (d) : exactRows d=true ↔ Direct d := by
  simp [exactRows,Direct,List.all_eq_true]

theorem withoutProjection {d} (h : Direct d) (f : Facts) :
    routing d f=d ∧ comparison d=actual d := by
  have map : d.book.rows.map (fun r => (role r).entry r.day) =
      d.book.rows.map (fun r => r.wire.entry r.day) := by
    have path (xs : List ReimbursementCost.Payment) (sub : ∀ r ∈ xs, r ∈ d.book.rows) :
        xs.map (fun r => (role r).entry r.day)=xs.map (fun r => r.wire.entry r.day) := by
      induction xs with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.map,←(h r (sub r (.head _))).2,ih (fun a j => sub a (.tail _ j))]
    exact path _ (fun _ j => j)
  exact ⟨route_identity d f fun r j => by simp [booked,(h r j).1],
    by simp only [comparison,actual,ReimbursementCost.expand,map]⟩

def Consistent (i : Input) (f : Facts) (z : Integrated.Report) (v : Variant) :=
  Full i.file f ∧ Valid (plan i f) z v




structure Output where
  original : Input
  events : List Life.Event
  raw : Except Integrated.Error Integrated.Report
  audited : Bool
  conditional : List ReturnBeforeExpense.SurplusMap.Answer
  direct : List ReturnBeforeExpense.SurplusMap.Answer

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

end Dogma.Repeat.GiftLedger.Separated
