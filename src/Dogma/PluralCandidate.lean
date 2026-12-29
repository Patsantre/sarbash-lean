import Dogma.PluralOpenMail
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace Dogma.Plural.External.Window
open Active



theorem first (f : Letter → Bool) (es : List Letter) :
    (∀ e∈es,f e=false) ∨
    ∃ e∈es, f e=true ∧ ¬∃ h∈es, f h=true ∧ h.time.earlier e.time=true := by
  induction es with
  | nil => simp
  | cons e es ih =>
    rcases ih with empty|⟨y,m,g,u⟩
    · cases a : f e
      · exact .inl (by simp [a];exact empty)
      · refine .inr ⟨e,List.mem_cons_self ..,a,?_⟩
        rintro ⟨h,i,k,b⟩
        rcases List.mem_cons.mp i with rfl|r
        · simp [Moment.earlier] at b
        rw [empty h r] at k;contradiction
    by_cases v : f e=true ∧ e.time.earlier y.time=true
    · refine .inr ⟨e,List.mem_cons_self ..,v.1,?_⟩
      rintro ⟨h,i,k,b⟩
      rcases List.mem_cons.mp i with rfl|r
      · simp [Moment.earlier] at b
      exact u ⟨h,r,k,Moment.trans b v.2⟩
    refine .inr ⟨y,List.mem_cons_of_mem e m,g,?_⟩
    rintro ⟨h,i,k,b⟩
    rcases List.mem_cons.mp i with rfl|r
    · exact v ⟨k,b⟩
    exact u ⟨h,r,k,b⟩

theorem found (v a d t es) (h : free a d t es=false) :
    ∃ p, p ∈ candidates v a d t es := by
  rcases first (live a d t) es with n|⟨e,m,g,u⟩
  · rw [(free_iff ..).mpr n] at h;contradiction
  exact ⟨_,(chosen_iff ..).mpr ⟨e,m,rfl,g,.inr u⟩⟩

theorem liftCandidate (v a d t es xs p)
    (l : ∀ e∈es, live a d t (shift xs e)=live a d t e)
    (h : p ∈ candidates v a d t es) :
    p ∈ candidates v a d t (es.map (shift xs)) := by
  obtain ⟨e,m,r,u,f⟩ := (chosen_iff ..).mp h
  refine (chosen_iff ..).mpr ⟨shift xs e,List.mem_map.mpr ⟨e,m,rfl⟩,r,(l e m).trans u,?_⟩
  refine f.imp_right ?_
  rintro no ⟨z,i,k,b⟩
  obtain ⟨w,o,rfl⟩ := List.mem_map.mp i
  rw [l w o] at k
  have p : w.time.earlier e.time=true := by
    by_cases s : e.time.through w.time=true
    · have y := monotone xs _ _ s
      simp only [Moment.through_iff,Moment.before_iff,shift] at b y;omega
    simp only [Moment.through_iff,Moment.before_iff] at s ⊢;omega
  exact no ⟨w,o,k,p⟩

theorem preserves (v a d t es xs)
    (l : ∀ e∈es, live a d t (shift xs e)=live a d t e)
    (ok : target v a d t (es.map (shift xs))≠.contested) :
    target v a d t es=target v a d t (es.map (shift xs)) := by
  have s : free a d t (es.map (shift xs))=free a d t es := by
    rw [Bool.eq_iff_iff,free_iff,free_iff]
    constructor
    · exact fun h e m => (l e m).symm.trans (h _ (List.mem_map.mpr ⟨e,m,rfl⟩))
    intro h e m
    obtain ⟨e,i,rfl⟩ := List.mem_map.mp m
    rw [l e i,h _ i]
  cases k : target v a d t (es.map (shift xs)) with
  | contested => contradiction
  | choice =>
    rw [voluntary,←free_iff,←s]
    exact (free_iff ..).mpr ((voluntary ..).mp k)
  | only p =>
    obtain ⟨n,_,r⟩ := (claimant ..).mp k
    rw [s] at n
    obtain ⟨b,m⟩ := found v _ _ _ _ n
    have all (j) (g : j ∈ candidates v a d t es) := r j (liftCandidate _ _ _ _ _ _ _ l g)
    exact (claimant ..).mpr ⟨n,all b m ▸ m,all⟩

theorem activeMap (q ps es xs ys) (g : Adequate q.a ps es xs) (m : Allow q ps ys)
    (e) (u : e∈es++ys) :
    live q.a q.d (after q.t) (shift xs e)=live q.a q.d (after q.t) e := by
  rcases (member ..).mp u with h|h
  · simp [shift,fixed _ _ (g.2.2.2.2.2 e h)]
  have i := offered _ _ _ _ _ g m
  rw [active _ _ _ m e h,active _ _ _ (sound _ _ _ _ i) _ (List.mem_map.mpr ⟨e,h,rfl⟩)]
end Dogma.Plural.External.Window
