import Dogma.LateRisk


set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Redress.Delay
namespace Interval

def next (x : Moment) := Moment.mk x.day (x.pos+1)
theorem after (x y : Moment) : x.earlier y=true ↔ (next x).through y=true := by
  simp only [next,Moment.before_iff,Moment.through_iff]
  omega

theorem highest (xs : List Moment) (w p : Moment) (m : p∈xs) (k : p.through w=true) :
    ∃ a ∈ xs, a.through w=true ∧ ∀ x ∈ xs, x.through w=true → x.through a=true := by
  have aux (ys : List Moment) (u : Moment) (z : u.through w=true) :
      ∃ a, (a=u ∨ a∈ys) ∧ a.through w=true ∧ u.through a=true ∧
        ∀ x ∈ ys, x.through w=true → x.through a=true := by
    induction ys with
    | nil => exact ⟨u,.inl rfl,z,by simp [Moment.through_iff],by simp⟩
    | cons y ys ih =>
      obtain ⟨a,s,t,b,j⟩ := ih
      by_cases hy : y.through w=true ∧ a.through y=true
      · refine ⟨y,.inr (by simp),hy.1,?_,?_⟩
        · simp only [Moment.through_iff] at b hy ⊢; omega
        intro x i v
        rcases List.mem_cons.mp i with rfl|i
        · simp [Moment.through_iff]
        have u' := j x i v
        simp only [Moment.through_iff] at u' hy ⊢; omega
      · refine ⟨a,s.imp_right (List.mem_cons_of_mem _),t,b,?_⟩
        intro x i v
        rcases List.mem_cons.mp i with rfl|i
        · simp only [Moment.through_iff] at v hy ⊢; omega
        exact j x i v
  obtain ⟨a,q,t,_,r⟩ := aux xs p k
  exact ⟨a,q.elim (fun h => h.symm ▸ m) id,t,r⟩

def cuts (c : Calendar) (p : Moment) := p :: next c.due :: c.barriers.map Span.finish
def available (c : Calendar) (n : Nat) (p stop : Moment) :=
  (cuts c p).any fun a => p.through a && continuous .exclusion c n a stop

theorem complete (c n p stop) : available c n p stop=true ↔
    ∃ w, p.through w=true ∧ w.earlier stop=true ∧
      ∀ t, w.through t=true → t.earlier stop=true → lateDebt c n t=true := by
  simp only [available,List.any_eq_true,Bool.and_eq_true,throughout]
  constructor
  · rintro ⟨w,_,r,h,g⟩; exact ⟨w,r,h,g⟩
  rintro ⟨w,r,h,g⟩
  obtain ⟨a,j,u,b⟩ := highest (cuts c p) w p (by simp [cuts]) r
  have wd := g w (by simp [Moment.through_iff]) h
  obtain ⟨paid,d,no⟩ := (debtor_iff ..).mp wd
  have due := (after ..).mpr (b (next c.due) (by simp [cuts]) ((after ..).mp d))
  refine ⟨a,j,b p (by simp [cuts]) r,?_,?_⟩
  · simp only [Moment.before_iff,Moment.through_iff] at u h ⊢; omega
  intro t at' ts
  by_cases k : w.through t=true
  · exact g t k ts
  rw [debtor_iff]
  refine ⟨?_,?_,?_⟩
  · simp only [openAt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at paid ⊢
    refine ⟨paid.1,fun i m => ?_⟩
    have n' := paid.2 i m
    cases z : i.fst.covers n <;> simp [z,Moment.before_iff] at n' ⊢
    simp only [Moment.through_iff] at k; omega
  · simp only [Moment.before_iff,Moment.through_iff] at due at' ⊢; omega
  intro x old rel atT
  by_cases done : x.finish.through w=true
  · have low := b x.finish (by simp [cuts]; right; right; exact ⟨x,old,rfl⟩) done
    simp only [ongoing,Bool.and_eq_true,Moment.through_iff,Moment.before_iff] at low at' atT
    omega
  apply no x old rel
  simp only [ongoing,Bool.and_eq_true,Moment.through_iff,Moment.before_iff] at atT k done ⊢
  omega
end Interval
end Dogma.Redress.Delay
