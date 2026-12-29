import Dogma.SeriesExtensionSound
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000



namespace Dogma.Public.PlanReview
open Repeat.Slice.Resolution Repeat.Slice.Resolution.Next


theorem selected (q p x t) :
    (∃ c, journalPlan q=.ok c ∧ c.way=p ∧ c.allocation=x ∧ t ∈ c.schedules) ↔
    Selected q p x t := selected_iff ..

theorem realized (q) : (∃ c, journalPlan q=.ok c) ↔
    ∃ p x t, Selected q p x t := by
  constructor
  · rintro ⟨c,h⟩
    have ne := ((committed_iff ..).mp h).2.2.1
    cases e : c.schedules with
    | nil => contradiction
    | cons t ts =>
      exact ⟨c.way,c.allocation,t,(selected ..).mp ⟨c,h,rfl,rfl,by simp [e]⟩⟩
  · rintro ⟨p,x,t,k⟩
    obtain ⟨c,a,_⟩ := (selected ..).mpr k
    exact ⟨c,a⟩

theorem impossible (q) :
    (∃ e, journalPlan q=.error e) ↔ ∀ p x t, ¬ Selected q p x t := by
  have u := realized q
  cases h : journalPlan q with
  | ok c =>
    obtain ⟨p,x,t,v⟩ := u.mp ⟨c,h⟩
    exact ⟨by rintro ⟨e,w⟩; contradiction, fun no => False.elim (no p x t v)⟩
  | error e =>
    refine ⟨fun _ p x t k => ?_,fun _ => ⟨e,rfl⟩⟩
    obtain ⟨c,m⟩ := u.mpr ⟨p,x,t,k⟩
    rw [h] at m
    contradiction

def Reason (q : Repeat.Slice.Resolution.Request) : Rejection → Prop
  | .noUniform => q.uniform=none
  | .unsupported => ∃ p, q.uniform=some p ∧ p.pool≠.excess
  | .history e => ∃ p, q.uniform=some p ∧ p.pool=.excess ∧ singlePlan q=.error e
  | .incompatible => ∃ p u, q.uniform=some p ∧ p.pool=.excess ∧ singlePlan q=.ok u ∧
      ∀ t ∈ u.schedules, ¬ Respects q.atDays p t

private theorem noPath (q p u) (h : singlePlan q=.ok u) :
    u.schedules.filter (fitsBook p)=[] ↔ ∀ t ∈ u.schedules, ¬ Respects q.atDays p t := by
  constructor
  · intro z t m e
    have a : t ∈ u.schedules.filter (fitsBook p) :=
      List.mem_filter.mpr ⟨m,(fitsBook_iff q u h p t m).mpr e⟩
    rw [z] at a
    contradiction
  · intro k
    cases a : u.schedules.filter (fitsBook p) with
    | nil => rfl
    | cons t ts =>
      have m : t ∈ u.schedules.filter (fitsBook p) := by simp [a]
      obtain ⟨s,i⟩ := List.mem_filter.mp m
      exact False.elim (k t s ((fitsBook_iff q u h p t s).mp i))

theorem reason (q e) : journalPlan q=.error e ↔ Reason q e := by
  constructor
  · intro h
    unfold journalPlan committed at h
    split at h
    · rename_i a
      cases h
      exact a
    rename_i p a
    split at h
    · rename_i b
      cases h
      exact ⟨p,a,b⟩
    rename_i b
    have pos := Classical.byContradiction b
    split at h
    · rename_i x old
      cases h
      exact ⟨p,a,pos,old⟩
    rename_i u old
    simp only [Next.filter] at h
    split at h
    · rename_i no
      cases h
      have z : u.schedules.filter (fitsBook p)=[] := by
        cases hh : u.schedules.filter (fitsBook p) with
        | nil => rfl
        | cons t ts => rw [hh] at no; contradiction
      exact ⟨p,u,a,pos,old,(noPath q p u old).mp z⟩
    contradiction
  · cases e with
    | noUniform =>
      intro h
      change q.uniform=none at h
      simp only [journalPlan,committed,h]
    | unsupported =>
      rintro ⟨p,a,b⟩
      simp only [journalPlan,committed,a,if_pos b]
    | history e =>
      rintro ⟨p,a,b,old⟩
      simp only [journalPlan,committed,a,b,ne_eq,not_true_eq_false,if_false,old]
    | incompatible =>
      rintro ⟨p,u,a,b,old,noneLeft⟩
      have z := (noPath q p u old).mpr noneLeft
      simp only [journalPlan,committed,a,b,ne_eq,not_true_eq_false,if_false,old,Next.filter,z,List.isEmpty,if_true]

theorem attempted (q b z) :
    tryRepayment q b=.ok z ↔
      ∃ u v, journalPlan q=.ok u ∧ Fresh q.atDays u.way b ∧
        journalPlan (appended q b)=.ok v ∧ u.allocation=v.allocation ∧
        connected q.atDays b u v≠[] ∧ z=⟨u.way,u.allocation,connected q.atDays b u v⟩ :=
  attempt_iff ..

theorem earlier (q b e) : tryRepayment q b=.error (.earlier e) ↔ Reason q e := by
  rw [←reason]
  cases a : committed q with
  | error i => simp only [tryRepayment,journalPlan,attempt,a,Except.error.injEq,Problem.earlier.injEq]
  | ok u =>
    simp only [tryRepayment,journalPlan,attempt,a]
    split
    · cases _j : committed (appended q b) with
      | error l => simp
      | ok v =>
        simp only [Next.join]
        split
        · simp
        · split <;> simp
    · simp

theorem continues (q b) : (∃ z, tryRepayment q b=.ok z) ↔
    ∃ p x a c, CanContinue q b p x a c := by
  constructor
  · rintro ⟨z,t⟩
    obtain ⟨_,_,_,a,c,m⟩ := positive q b z t
    exact ⟨z.path,z.allocation,a,c,(extension_iff ..).mp ⟨z,t,rfl,rfl,m⟩⟩
  · rintro ⟨p,x,a,c,k⟩
    obtain ⟨z,t,_⟩ := (extension_iff ..).mpr k
    exact ⟨z,t⟩
end Dogma.Public.PlanReview
