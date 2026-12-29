import Dogma.CessionOutcomes



set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Cession.Mail.Scope

def Same (b c : Box) :=
  ∀ m l,(l∈b.letters ∧ Concerns b.view m l) ↔ (l∈c.letters ∧ Concerns c.view m l)

theorem insert (v a z ps l) (unrelated : related v l.about l=false) :
    Same ⟨v,a++l::z,ps⟩ ⟨v,a++z,ps⟩ := by
  intro m y
  have h : ¬ Concerns v m l := by
    intro g
    have b := (related_iff ..).mpr g
    rw [←g.1,unrelated] at b
    contradiction
  have add (xs ys : List Letter) : y∈xs++ys ↔ y∈xs ∨ y∈ys := by
    induction xs <;> simp_all only [List.nil_append,List.not_mem_nil,false_or,List.cons_append,
      List.mem_cons,or_assoc]
  simp only [add,List.mem_cons]
  by_cases e : y=l
  · simp [e,h]
  simp [e]

theorem foreign (v p q ps l) (a : l.addressed≠l.about.debtor) :
    Same ⟨v,p++l::q,ps⟩ ⟨v,p++q,ps⟩ :=
  insert _ _ _ _ _ (by simp [related,a])

theorem communicated (b c) (h : Same b c) (t m) : seen b t m=seen c t m := by
  rw [Bool.eq_iff_iff,notified,notified]
  simp only [Effective,←and_assoc]
  exact exists_congr (fun l => and_congr (h m l) Iff.rfl)

theorem prior (b c) (h : Same b c) (t m) :
    priorDelivery b t m=priorDelivery c t m := by
  rw [Bool.eq_iff_iff]
  simp only [priorDelivery,List.any_eq_true,Bool.and_eq_true,effective_iff,
    Effective,←and_assoc]
  exact exists_congr (fun l => and_congr (and_congr (h m l) Iff.rfl) Iff.rfl)

theorem dates (b c) (h : Same b c) (t ms) : datesIn b t ms=datesIn c t ms := by
  rw [Bool.eq_iff_iff,chainDates,chainDates]
  constructor
  · intro g m u l i k
    obtain ⟨e,f⟩ := (h m l).mpr ⟨i,k⟩
    exact g m u l e f
  intro g m u l i k
  obtain ⟨e,f⟩ := (h m l).mp ⟨i,k⟩
  exact g m u l e f

theorem latest (b c t ms) (h : ∀ m,seen b t m=seen c t m) : last b t ms=last c t ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => rw [last,last,ih,h]

theorem samples (b c) (h : Same b c) (t a ms) :
    last (sample b t a) t ms=last (sample c t a) t ms := by
  apply latest
  intro m
  rw [Bool.eq_iff_iff,inSample,inSample,prior _ _ h,communicated _ _ h]

theorem targetEq (b c) (h : Same b c) (t k ms) : target b t k ms=target c t k ms := by
  rw [target,target,latest b c t ms (communicated _ _ h t)]

theorem steadyEq (b c) (h : Same b c) (t ms q) : steady b t ms q=steady c t ms q := by
  simp only [steady,latest b c t ms (communicated _ _ h t),samples b c h]

theorem stepEq (b c) (h : Same b c) (s x) : next b s x=next c s x := by
  simp only [next,uncertain,steadyEq b c h,dates b c h,consume,discharge,addressee,targetEq b c h]

theorem runEq (b c) (h : Same b c) (xs s) : run b s xs=run c s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [run,stepEq _ _ h,ih]

theorem reviewEq (b c) (h : Same b c) (r t xs) : review r b t xs=review r c t xs := by
  simp only [review,runEq _ _ h]
end Dogma.Cession.Mail.Scope
