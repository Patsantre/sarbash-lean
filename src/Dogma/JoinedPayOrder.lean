import Dogma.JoinedPayIntegrity
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 8500000
namespace Dogma.Joined.Payments
open Cession Offset
theorem splitAt (t : Moment) (xs : List (Item Delivery)) (h : Trace.Admissible xs) :
    xs.filter (fun x => x.time.earlier t) ++ xs.filter (fun x => !x.time.earlier t)=xs := by
  induction h with
  | nil => rfl
  | cons a rest _ later ih =>
    cases ha : a.time.earlier t with
    | true => simp [List.filter,ha,ih]
    | false =>
      have no : ∀ x ∈ rest, x.time.earlier t=false := by
        intro x hx
        apply Bool.eq_false_iff.mpr
        intro hx'
        have ax : a.time.earlier x.time=true := by rw [Moment.before_iff];exact (later x hx).2
        have ea := Moment.trans ax hx'
        rw [ha] at ea
        cases ea
      have empty : rest.filter (fun x => x.time.earlier t)=[] := by
        cases ec : rest.filter (fun x => x.time.earlier t) with
        | nil => rfl
        | cons x l =>
          have m : x ∈ rest.filter (fun x => x.time.earlier t) := by simp [ec]
          have e := (List.mem_filter.mp m).2
          rw [no x (List.mem_filter.mp m).1] at e
          cases e
      rw [empty,List.nil_append] at ih
      simp [List.filter,ha,empty,ih]

theorem chronology (b p y) (a : (p,y) ∈ (run b).answers) :
    (y.firstPart.entries ++ y.secondPart.entries).map Receipt.actual=
      b.original.cash::b.more ∧
    (∀ e ∈ y.firstPart.entries, e.actual.time.earlier b.original.testAt=true) ∧
    (∀ e ∈ y.secondPart.entries, b.original.testAt.earlier e.actual.time=true) ∧
    (∀ e ∈ y.firstPart.entries, ∀ j ∈ y.secondPart.entries, e.actual.uid ≠ j.actual.uid) := by
  have h := (samePlan b p y a).2.1
  have k := books b p y a
  have l : ∀ e ∈ y.firstPart.entries, e.actual ∈ early b := by
    intro x m
    rw [← k.1]
    exact List.mem_map.mpr ⟨x,m,rfl⟩
  have r : ∀ e ∈ y.secondPart.entries, e.actual ∈ late b := by
    intro x m
    rw [← k.2.1]
    exact List.mem_map.mpr ⟨x,m,rfl⟩
  refine ⟨?_,fun x m => ((fixed b h _).1.mp (l x m)).2,
    fun x m => after b h _ (r x m),fun x m z n => unique b h _ _ (l x m) (r z n)⟩
  rw [List.map_append,k.1,k.2.1]
  have ad := h.2.1
  cases ad with
  | cons _ _ g _ =>
    exact congrArg (List.cons b.original.cash) (splitAt b.original.testAt b.more g)

end Dogma.Joined.Payments
