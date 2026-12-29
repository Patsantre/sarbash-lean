import Dogma.ResumeDelay


set_option autoImplicit false
namespace Dogma.Redress.Delay.Edge

def mark (t : Moment) (after : Bool := false) := Moment.mk t.day (2*t.pos+after.toNat)
def expand (x : Span) := {x with start:=mark x.start, finish:=mark x.finish}
def entries (c : Calendar) : Calendar :=
  ⟨c.debt,mark c.due,c.stops.map (fun p => (p.1,mark p.2)),c.barriers.map expand⟩

theorem earlier (s t a) : (mark s a).earlier (mark t)=s.earlier t := by
  apply Bool.eq_iff_iff.mpr
  cases a <;> simp [Moment.before_iff,mark] <;> omega

theorem through (s t a) : (mark s).through (mark t a)=s.through t := by
  apply Bool.eq_iff_iff.mpr
  cases a <;> simp [Moment.through_iff,mark] <;> omega

theorem second (s t) : (mark s).earlier (mark t true)=s.through t := by
  apply Bool.eq_iff_iff.mpr
  simp [Moment.before_iff,Moment.through_iff,mark]; omega

theorem alive (c n t a) : openAt (entries c) n (mark t a)=openAt c n t := by
  apply Bool.eq_iff_iff.mpr
  simp [openAt,entries,List.all_eq_true,earlier]

theorem rests (c n t a) : paused (entries c) n (mark t a)=paused c n t := by
  apply Bool.eq_iff_iff.mpr
  rw [paused,paused,List.any_eq_true,List.any_eq_true]
  constructor
  · rintro ⟨g,h,p⟩
    obtain ⟨w,k,rfl⟩ := List.mem_map.mp h
    exact ⟨w,k,by simpa [entries,affects,ongoing,excuse,expand,earlier,through] using p⟩
  · rintro ⟨g,h,p⟩
    exact ⟨expand g,List.mem_map.mpr ⟨g,h,rfl⟩,
      by simpa [entries,affects,ongoing,excuse,expand,earlier,through] using p⟩

theorem same (c n t) : lateDebt (entries c) n (mark t)=lateDebt c n t := by
  unfold lateDebt late
  rw [alive,rests]
  simp [entries,earlier]

theorem state (c n t) :
    lateDebt (entries c) n (mark t true)=true ↔
    openAt c n t=true ∧ c.due.through t=true ∧ paused c n t=false := by
  unfold lateDebt late
  rw [alive,rests]
  simp [entries,second,and_assoc]

def first (c : Calendar) (p : Part) (cut : Moment) :=
  c.due.earlier cut && covers (entries c) p (mark c.due true)

theorem first_iff (c p t) :
    first c p t=true ↔ c.due.earlier t=true ∧ p.lo<p.hi ∧ p.hi≤c.debt.units ∧
    ∀ n, p.lo≤n → n<p.hi → openAt c n c.due=true ∧ paused c n c.due=false := by
  rw [first,Bool.and_eq_true,allParts]
  simp only [state,show c.due.through c.due=true by simp [Moment.through_iff],true_and]
  rfl

theorem timely (c p t n) (a : p.lo≤n) (b : n<p.hi)
    (h : openAt c n c.due=false ∨ prevents c n c.due=true) :
    first c p t=false := by
  rw [←Bool.not_eq_true,first_iff]
  intro x
  obtain ⟨w,z⟩ := x.2.2.2 n a b
  rcases h with h|h
  · simp [w] at h
  · obtain ⟨g,m,q,r,k⟩ := (show ∃ g ∈ c.barriers, affects c.debt n g=true ∧
        ongoing g c.due=true ∧ g.prevents=true by simpa [prevents,List.any_eq_true,and_assoc] using h)
    have o : paused c n c.due=true :=
      (List.any_eq_true ..).mpr ⟨g,m,by simp [q,r,excuse,k]⟩
    simp [o] at z

theorem noSlot (d t : Moment)
    (a : d.earlier t=true) (b : t.earlier (Interval.next d)=true) : False := by
  rw [Interval.after,Moment.through_iff] at a
  rw [Moment.before_iff] at b
  omega

end Dogma.Redress.Delay.Edge
