import Dogma.FutureSubject


set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Cession.Prospect.Named.General

def point (z : Outcome) : At → Moment
  | .birth t => t
  | .transfer => z.acquired.date

theorem commute (x xs v t) : stock (sphere x xs v) t=sphere x (stock xs t) v := by
  have g (f : Sale → Bool) : stock (xs.filter f) t=(stock xs t).filter f := by
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      unfold stock at *
      cases a : f y <;> cases b : y.born.through t <;> simp [List.filter_cons,a,b,ih]
  cases v <;> simp only [sphere,g]

theorem chose (f a d xs x v cut seen ok c ps form n u)
    (h : transfer f a d xs x v cut seen ok c ps form n=some u) :
    Selected d (sphere x (stock xs (point u f)) v) x v (point u f) seen := by
  obtain ⟨z,w,_,k,_,_,_,e⟩ := (transmitted ..).mp h
  cases f with
  | birth t => exact z.2.2.2
  | transfer =>
    obtain ⟨_,_,_,m⟩ := (current_iff ..).mp k
    obtain ⟨t,_,_,_,_,l,_,_,q⟩ := (snapshot_iff ..).mp m
    rw [commute] at l
    simp only [point,e,q]
    exact l

theorem reference (d xs x i t s u r)
    (h : Selected d xs x (.byEntry i t s) u r) :
    ref x=i ∧ t.through u=true ∧ s.earlier t=false ∧ s.through r=true := by
  have e := h.2.2.2.2
  rcases e with e|⟨e,_⟩|⟨j,k,e,y,b,g⟩
  · cases e
  · cases e
  obtain ⟨rfl,rfl,rfl⟩ := Choice.byEntry.inj e
  exact ⟨rfl,b,y,g⟩

theorem before (d xs x y v t k s r) (single : v≠.each) (a : Moment.through k t=true)
    (p : Selected d (sphere x (stock xs t) v) x v t s)
    (q : Selected d (sphere y (stock xs k) v) y v k r) : x=y := by
  have entered : y∈stock xs t := by
    obtain ⟨m,b⟩ := (stock_iff ..).mp (among _ _ _ _ q.2.2.1)
    apply (stock_iff ..).mpr
    refine ⟨m,?_⟩
    simp only [Moment.through_iff] at a b ⊢
    omega
  cases v with
  | each => contradiction
  | one => exact (oneName p).2.2 y entered q.2.2.2.1
  | byEntry i f g =>
    have e := (reference _ _ _ _ _ _ _ _ p).1
    have b := (reference _ _ _ _ _ _ _ _ q).1
    apply uniqueRef p.2.1 _ _ (e.trans b.symm)
    · exact (series_iff ..).mpr ⟨p.2.2.1,p.2.2.2.1⟩
    · exact (series_iff ..).mpr ⟨List.mem_filter.mpr ⟨entered,by simp [b]⟩,q.2.2.2.1⟩

theorem unique (v : Choice) (single : v≠.each) (f a d xs x cut seen ok c ps form n u)
    (h : transfer f a d xs x v cut seen ok c ps form n=some u)
    (y cut' seen' ok' c' ps' form' n' u')
    (j : transfer f a d xs y v cut' seen' ok' c' ps' form' n'=some u') : x=y := by
  have p := chose _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  have q := chose _ _ _ _ _ _ _ _ _ _ _ _ _ _ j
  have t : (point u' f).through (point u f)=true ∨ (point u f).through (point u' f)=true := by
    simp only [Moment.through_iff];omega
  rcases t with t|t
  · exact before _ _ _ _ _ _ _ _ _ single t p q
  exact (before _ _ _ _ _ _ _ _ _ single t q p).symm
end Dogma.Cession.Prospect.Named.General
