import Dogma.IndemnityBook
set_option autoImplicit false
namespace Dogma.Indemnify.Title

def State.acquired (s : State) := s.moved+s.toProvider

theorem back (f n s e) : moved f .proportional n s e≤credit n s e := by
  by_cases h : 0<moved f .proportional n s e
  · obtain ⟨_,_,_,_,_,r⟩ := (amount f _ n s e _ h).mp rfl
    simp only [request] at r; omega
  omega

theorem supported (f n) (s : State) (es : List (Item Delivery)) (h : s.acquired≤s.covered) :
    let z := es.foldl (step f .proportional n) s
    z.acquired≤z.covered := by
  induction es generalizing s with
  | nil => exact h
  | cons e _es ih =>
    apply ih
    have k := back f n s e
    unfold step
    cases addressee f n e <;> simp [State.acquired,book,credit] at * <;> omega

theorem limited (f w es z) (h : review f .proportional w es=some z) :
    z.moved+z.toProvider≤z.covered ∧ z.moved+z.toProvider≤f.original.b.units := by
  have a := (conservation _ _ _ _ _ h).1
  obtain ⟨_,_,rfl⟩ := (accounted ..).mp h
  exact ⟨supported f f.damage.gross (start f) (seen w es) (Nat.le_refl 0),by omega⟩

theorem retained (f p n s e) (v : f.wrongful=false ∨ f.sameLoss=false) :
    moved f p n s e=0 := by
  by_cases h : 0<moved f p n s e
  · obtain ⟨_,a,b,_⟩ := (amount _ _ _ _ _ _ h).mp rfl
    rcases v with x|x <;> simp [x] at *
  omega

theorem ineffective (f : File) (p n) (s : State) (es : List (Item Delivery))
    (v : f.wrongful=false ∨ f.sameLoss=false) (h : s.acquired=0) :
    (es.foldl (step f p n) s).acquired=0 := by
  induction es generalizing s with
  | nil => exact h
  | cons e _es ih =>
    apply ih
    simp only [step,retained _ _ _ _ _ v]
    cases addressee f n e <;> simp [book,State.acquired] at * <;> omega

theorem noPassing (f p w es z) (h : review f p w es=some z)
    (v : f.wrongful=false) : z.moved=0 ∧ z.toProvider=0 := by
  obtain ⟨_,_,rfl⟩ := (accounted ..).mp h
  have k := ineffective f p f.damage.gross (start f) (seen w es) (.inl v) rfl
  simp only [State.acquired] at k
  omega

theorem opening (f n e v) (ok : sameCase f=true) (w : f.wrongful=true)
    (l : f.sameLoss=true) (m : Qualifies (obligation f.terms n) e)
    (d : f.damage.since.through e.time=true) :
    moved f v n (start f) e=min f.original.b.units (request v n (start f) e) := by
  by_cases k : 0<min f.original.b.units (request v n (start f) e)
  · exact (amount _ _ _ _ _ _ k).mpr ⟨ok,w,l,m,d,rfl⟩
  by_cases u : 0<moved f v n (start f) e
  · exact ((amount _ _ _ _ _ _ u).mp rfl).2.2.2.2.2.symm
  omega

def payableToVictim (f : File) (s : State) :=
  min s.retained (f.damage.gross-s.recovery)

theorem fullStops (f s) (h : s.recovery=f.damage.gross) :
    payableToVictim f s = 0 ∧ ∀ x a, (book s f.damage.gross x a .original).toVictim=s.toVictim := by
  simp [payableToVictim,book,h]

theorem paidByProvider (f n s e) (h : 0 < moved f .afterFull n s e) :
    s.covered + credit n s e = n ∧ s.toVictim = 0 := by
  have w := ((amount f .afterFull n s e _ h).mp rfl).2.2.2.2.2
  simp only [request] at w
  split at w
  · next v =>
    refine ⟨v.2,?_⟩
    simp [credit,State.recovery] at v
    omega
  · omega

theorem fullCourse (f : File) (n : Nat) (es : List (Item Delivery)) (s : State) (within : s.recovery ≤ n)
    (valid : 0 < s.acquired → s.covered = n) :
    let z := es.foldl (step f .afterFull n) s
    0 < z.acquired → z.covered = n := by
  induction es generalizing s with
  | nil => exact valid
  | cons e es ih =>
    let a := moved f .afterFull n s e
    have h := invariant s n e.what.units a (addressee f n e) (bound ..) within
    apply ih _ h.2.1
    intro granted
    by_cases earlier : 0 < s.acquired
    · have v := valid earlier
      have b := h.2.1
      simp only [State.recovery] at b
      omega
    have q : 0 < a := by
      cases m : addressee f n e <;> simp [m,book,State.acquired] at granted earlier <;> omega
    have ok := (paidByProvider f n s e q).1
    have eligible := (amount f .afterFull n s e _ q).mp rfl
    have l : addressee f n e = .coverage := (route ..).mpr ⟨eligible.2.2.2.2.1,eligible.2.2.2.1⟩
    simp only [l,book]
    exact ok

theorem onlyAfterFull (f w es z) (h : review f .afterFull w es = some z)
    (shift : 0 < z.acquired) : z.covered = f.damage.gross ∧ z.toVictim = 0 := by
  have b := (conservation _ _ _ _ _ h).2.1
  obtain ⟨_,_,rfl⟩ := (accounted ..).mp h
  have eq := fullCourse f f.damage.gross (seen w es) (start f) (Nat.zero_le _)
    (by simp [start,State.acquired]) shift
  exact ⟨eq, by omega⟩

end Dogma.Indemnify.Title
