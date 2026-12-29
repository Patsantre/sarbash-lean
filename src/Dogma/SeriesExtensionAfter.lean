import Dogma.SeriesExtensionData
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Repeat.Slice.Resolution.Next
open Life Life.Ledger Revision Integrated Common Series Series.Dates

theorem allVisible {α : Type} (xs : List α) (f : α → Bool)
    (yes : ∀ a ∈ xs, f a=true) : xs.filter f=xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [List.filter_cons,yes a (List.mem_cons_self ..),
      ih (fun x m => yes x (List.mem_cons_of_mem _ m))]

theorem sameFilters {α : Type} (xs : List α) (f g : α → Bool)
    (yes : ∀ a ∈ xs, f a=g a) : xs.filter f=xs.filter g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.filter_cons,yes a (List.mem_cons_self ..),
      ih (fun x m => yes x (List.mem_cons_of_mem _ m))]

theorem priorDocs (i p b) (h : Fresh i p b) :
    i.source.visibleDocs=i.source.documents ∧
    (extend i.source b).visibleDocs=i.source.documents := by
  constructor
  · exact allVisible _ _ (fun d m => decide_eq_true (h.2.2.2.1.2 d m).1)
  exact allVisible _ _ (fun d m => decide_eq_true (Nat.le_trans (h.2.2.2.1.2 d m).1 h.2.1))

theorem priorCash (i p b) (h : Fresh i p b) :
    DerivedReturn.observed (Calendar.last i) i.source.payouts=i.source.payouts ∧
    DerivedReturn.observed b.day (extend i.source b).payouts=i.source.payouts := by
  constructor
  · exact allVisible _ _ (fun r m => decide_eq_true (h.2.2.2.1.1 r m).1)
  exact allVisible _ _ (fun r m => decide_eq_true (Nat.le_trans (h.2.2.2.1.1 r m).1 h.2.1))

theorem parts (xs ys : List Event) (f : Event → Bool) (stop : ∀ e ∈ ys, f e=false) :
    (xs++ys).takeWhile f=xs.takeWhile f ∧
    (xs++ys).dropWhile f=xs.dropWhile f++ys := by
  induction xs with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,rfl⟩
    | cons a ys => simp [List.takeWhile,List.dropWhile,stop a (List.mem_cons_self ..)]
  | cons a xs ih =>
    cases h : f a <;> simp [List.takeWhile,List.dropWhile,h,ih]

theorem merge (xs ys : List Event) (rs : List DerivedReturn.Payout)
    (later : ∀ r ∈ rs, ∀ e ∈ ys, before r.event e=true) :
    DerivedReturn.weave (xs++ys) rs=DerivedReturn.weave xs rs++ys := by
  induction rs generalizing xs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨take,drop⟩ := parts xs ys (fun e => before e r.event) (by
      intro e m
      have h := later r (List.mem_cons_self ..) e m
      apply Bool.eq_false_iff.mpr
      intro opp
      simp only [before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Day] at h opp
      omega)
    simp only [DerivedReturn.weave,take,drop,
      ih _ (fun a k => later a (List.mem_cons_of_mem _ k)),List.append_assoc,List.cons_append]

theorem oldMarks (i p b) (h : Fresh i p b) (e)
    (mem : e ∈ Life.visible i.source.input.story.raw) :
    marks (extend i.source b).input.story.rules e=marks i.source.input.story.rules e := by
  have no : b.marks.filter (fun a => a.payment==e.id)=[] := by
    apply List.filter_eq_nil.mpr
    intro a m eq
    obtain ⟨x,t,rfl⟩ := List.mem_map.mp m
    exact ((h.2.2.2.2 x t).2.2.2.2 e (List.mem_filter.mp mem).1).1 ((beq_iff_eq ..).mp eq)
  change (i.source.input.story.rules.reimbursements++b.marks).filter (fun a => a.payment==e.id)=_
  rw [DerivedReturn.filter_append,no,List.append_nil];rfl

theorem newMarks (i p b) (h : Fresh i p b) (pool : p.pool=.excess)
    (e) (m : e ∈ b.events) :
    Revision.separate (extend i.source b).input.story.rules e=true := by
  obtain ⟨x,k,rfl⟩ := List.mem_map.mp m
  have way := (h.2.2.2.2 x k).2.1
  refine List.any_eq_true.mpr ⟨x.mark,List.mem_filter.mpr ⟨?_,by simp [Transfer.mark,Transfer.entry]⟩,?_⟩
  · exact List.mem_append_of_mem_right _ (List.mem_map.mpr ⟨x,k,rfl⟩)
  exact (beq_iff_eq ..).mpr (show x.way.pool=.excess by rw [way,pool])

theorem rulesKept (i p b) (h : Fresh i p b) (pool : p.pool=.excess) :
    (principalInput (extend i.source b).input.story).rules=
    (principalInput i.source.input.story).rules := by
  have no : b.marks.filter (fun a => a.path.pool != Pool.excess)=[] := by
    apply List.filter_eq_nil.mpr
    intro a m notExcess
    obtain ⟨x,t,rfl⟩ := List.mem_map.mp m
    exact (bne_iff_ne ..).mp notExcess
      (show x.way.pool=.excess by rw [(h.2.2.2.2 x t).2.1,pool])
  simp only [principalInput,extend,Integrated.Request.input,ProposalCheck.Request.input,
    DerivedReturn.filter_append,no,List.append_nil]

end Dogma.Repeat.Slice.Resolution.Next
