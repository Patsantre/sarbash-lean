import Dogma.OffsetDossier
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Dogma.Offset.Register.Audit

theorem cuts (es : List Event) (t u : Moment) (le : t.through u=true) :
    through (through es u) t=through es t := by
  simp only [Moment.through_iff] at le
  unfold through
  induction es with
  | nil => rfl
  | cons e es ih =>
    by_cases old : e.time.through t=true
    · have later : e.time.through u=true := by
        simp only [Moment.through_iff] at old ⊢; omega
      simp [List.filter_cons,later,old,ih]
    cases y : e.time.through u <;> simp [List.filter_cons,y,old,ih]

theorem initial (es : List Event) (t : Moment) (ok : Trace.Admissible es) :
    Trace.Admissible (through es t) ∧ ∃ tail, es=through es t ++ tail := by
  induction ok with
  | nil => exact ⟨.nil,[],rfl⟩
  | cons e es _ sep ih =>
    by_cases old : e.time.through t=true
    · have view : through (e::es) t=e::through es t := by simp [through,old]
      obtain ⟨ad,tail,h⟩ := ih
      rw [view]
      refine ⟨.cons _ _ ad (fun b mem => sep b (List.mem_filter.mp mem).1),tail,?_⟩
      exact congrArg (List.cons e) h
    have empty : through es t=[] := by
      apply List.filter_eq_nil.mpr
      intro a ha checked
      have h := (sep a ha).2
      simp only [Moment.through_iff] at old checked
      omega
    have view : through (e::es) t=[] := by simp [through,old] at empty ⊢; exact empty
    rw [view]
    exact ⟨.nil,_,rfl⟩

theorem splitDetails (r p s xs ys ds z) (h : Details r p s (xs++ys) ds z) :
    ∃ as_ bs q, ds=as_++bs ∧ Details r p s xs as_ q ∧ Details r p q ys bs z := by
  induction xs generalizing s ds with
  | nil => exact ⟨[],ds,s,rfl,.nil _,h⟩
  | cons a xs ih =>
    cases h with
    | @next _ _ _ d next _ u v tail =>
      obtain ⟨as_,bs,q,eq,t,k⟩ := ih _ _ tail
      exact ⟨(a.uid,d)::as_,bs,q,by rw [eq]; rfl,.next u v t,k⟩

theorem steps {r p s es ds z} (h : Details r p s es ds z) : Sequence r p s es z := by
  induction h with
  | nil => exact .nil _
  | next a b _ ih => exact .cons a b ih



theorem earlierAnswer (r p es t u ds z) (le : Moment.through t u=true)
    (ok : answer r p es u=.ok (ds,z)) :
    ∃ ys y ks fs, answer r p es t=.ok (ys,y) ∧ ds=ys++ks ∧
      through es u=through es t++fs ∧ Details r p y fs ks z ∧
      ∀ i, y.money i≤z.money i ∧ y.offset i≤z.offset i ∧
        (y.seen i=true → z.seen i=true) := by
  obtain ⟨order,proof⟩ := (exact ..).mp ok
  have h := initial _ t order
  rw [cuts es t u le] at h
  obtain ⟨ad,fs,eq⟩ := h
  rw [eq] at proof
  obtain ⟨ys,ks,y,same,first,last⟩ := splitDetails _ _ _ _ _ _ _ proof
  have empty : Lawful r {} := by intro i a _; exact Nat.zero_le _
  have bound := (allSteps (steps first) empty 0).1
  exact ⟨ys,y,ks,fs,(exact ..).mpr ⟨ad,first⟩,same,eq,last,
    fun i => (allSteps (steps last) bound i).2⟩

end Dogma.Offset.Register.Audit
