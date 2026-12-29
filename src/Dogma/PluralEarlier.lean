import Dogma.PluralRelevance
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Plural.External.Schedule
open Active

theorem incompatible (x d t p r) (q : known x d t=true) (k : p∈letters x)
    (a : May x p r) : live x.c.atDebt d (after t) (Mail.dated p r)≠true := by
  intro u
  obtain ⟨_,_,id,_,_,b,_⟩ := (live_iff ..).mp u
  obtain ⟨v,w⟩ := List.mem_filter.mp k
  have y := (known_iff ..).mp q p v w id.symm
  change r.earlier (after t)=true at b
  rw [atTime] at b
  obtain ⟨e,no,m,f,g⟩ := a
  rcases y with y|y|⟨s,_,y⟩
  · obtain ⟨_,z|⟨⟨l,i⟩,_⟩|⟨_,s,h⟩⟩ := (genuine ..).mp y
    · simp [e] at z
    · simp [no] at i
    rcases m with k|⟨_,k⟩
    · simp [k] at s
    simp only [Moment.through_iff,Moment.before_iff] at h k g
    omega
  · simp only [Moment.through_iff,Moment.before_iff] at b f y
    omega
  · rcases m with k|⟨_,k⟩
    · simp [k] at s
    simp only [Moment.through_iff,Moment.before_iff] at b k y
    omega

theorem hidden (x d t ps ys) (q : known x d t=true) (g : Permitted x ps ys)
    (p : ∀ i∈ps,i∈letters x) :
    ∀ e∈ys,live x.c.atDebt d (after t) e≠true := by
  induction g with
  | nil => simp
  | skip _ ih => exact ih (fun i m => p i (.tail _ m))
  | choose h _ ih =>
    intro e m
    rcases List.mem_cons.mp m with rfl|a
    · exact incompatible _ _ _ _ _ q (p _ (.head _)) h
    exact ih (fun i m => p i (.tail _ m)) e a

theorem noNew (x d t es fs ys v) (q : known x d t=true) (g : Dated x ys)
    (p : Order.Prior t ys fs) :
    target v x.c.atDebt d (after t) (es++fs)=target v x.c.atDebt d (after t) es := by
  rw [restrict]
  have c : fs.filter (live x.c.atDebt d (after t))=[] :=
    List.filter_eq_nil.mpr fun e h => hidden _ _ _ _ _ q g (fun i j => j) e (subset _ _ _ p e h)
  rw [c,List.append_nil]

theorem beforeOrSame (s t : Moment) :
    s.earlier (after t)=true ↔ s.earlier t=true ∨ s=t := by
  cases s;cases t
  simp only [atTime,Moment.through_iff,Moment.before_iff,Moment.mk.injEq]
  omega

theorem distinctTime (x w es) (s : separate x w=true)
    (u : Order.Prior w.time (messages x) es) :
    target x.priority x.c.atDebt w.what.giver (after w.time) es=
      External.address x w.what.giver w.time := by
  apply targets
  intro e
  constructor
  · rintro ⟨m,l⟩
    have a := subset _ _ _ u _ m
    obtain ⟨b,c,d,f,g,t,h⟩ := (live_iff ..).mp l
    refine ⟨a,(live_iff ..).mpr ⟨b,c,d,f,g,?_,h⟩⟩
    rcases (beforeOrSame ..).mp t with j|j
    · exact j
    have y := List.all_eq_true.mp s e a
    simp [j,d.symm,l] at y
  · rintro ⟨m,l⟩
    obtain ⟨b,c,d,f,g,t,h⟩ := (live_iff ..).mp l
    have z : e.time≠w.time := by
      intro eq
      rw [eq,Moment.before_iff] at t;omega
    exact ⟨presentLetter _ _ _ u e m z,(live_iff ..).mpr
      ⟨b,c,d,f,g,(beforeOrSame ..).mpr (Or.inl t),h⟩⟩

theorem legacy (x ys w b) (p : Dated x ys) (h : allows x w=some b) :
    dated x (trace x ys) w=some b := by
  unfold dated
  unfold allows at h
  split
  · rename_i e;rw [if_pos e] at h;exact h
  rename_i e
  rw [if_neg e] at h
  apply (Order.unanimous ..).mpr
  intro us g
  obtain ⟨es,fs,c,a,rfl⟩ := earlierLetters _ _ _ _ g
  rw [earlierResult]
  split at h
  · rename_i k
    rw [noNew _ _ _ _ _ _ _ k p a]
    split at h
    · rename_i j
      rw [distinctTime _ _ _ j c]
      exact h
    exact (Order.unanimous ..).mp h _ c
  · have d : x.effect=.fixed := by cases u : x.effect <;> simp_all
    rw [d,restrict]
    exact (External.variants ..).mp h _ c _ (thenAllowed _ _ _ _ _ _ p a)

theorem respects (x z d k) (p : World x z) : Respects x (entries x d k) (picked z.chosen) := by
  obtain ⟨ys,f,g,_⟩ := p
  exact fun w m b h => g w (List.mem_filter.mp m).1 b (legacy _ _ _ _ f h)
end Dogma.Plural.External.Schedule
