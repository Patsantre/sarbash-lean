import Dogma.LateTotals
set_option autoImplicit false

namespace Dogma.Redress.Delay.Register.Schedule
def Stops (m : File) (c : Calendar) (e : Request) (i : Nat) :=
  used c (context e) m.cut=true ∧ e.what.portion.covers i=true

theorem step (m c e i t) :
    openAt (advance m c e) i t=true ↔
    openAt c i t=true ∧ (Stops m c e i → t.earlier e.time=true) := by
  unfold advance afterLetter Stops
  cases h : used c (context e) m.cut with
  | false => simp
  | true =>
    obtain ⟨_,r,q,a⟩ := (used_iff ..).mp h
    have time : r.received=e.time := by
      cases p : e.what.refuses <;> simp [context,p] at q
      cases q; rfl
    simp [q,remaining,a,time]
    intro _; rfl

def Survives (m c) (es : List Request) (i t) :=
  openAt c i t=true ∧
    ∀ before e rest, es=before++e::rest → Stops m (after m c before) e i → t.earlier e.time=true

theorem cutoff (m c es i t) : openAt (after m c es) i t=true ↔ Survives m c es i t := by
  induction es generalizing c with
  | nil =>
    refine ⟨fun h => ⟨h,?_⟩,fun h => h.1⟩
    intro l e ys q
    cases l <;> contradiction
  | cons a es ih =>
    change openAt (after m (advance m c a) es) i t=true ↔ _
    rw [ih]
    constructor
    · rintro ⟨u,v⟩
      obtain ⟨k,h⟩ := (step ..).mp u
      refine ⟨k,?_⟩
      intro l e ys eq
      cases l with
      | nil => cases eq; exact h
      | cons y l =>
        obtain ⟨rfl,q⟩ := List.cons.inj eq
        exact v l e ys q
    rintro ⟨u,v⟩
    exact ⟨(step ..).mpr ⟨u,v [] a es rfl⟩,fun l e ys eq =>
      v (a::l) e ys (congrArg (List.cons a) eq)⟩

theorem exactCourse (v m xs c es u bs i t b)
    (ok : showAt v m xs c es=some (u,bs)) :
    (openAt u i t=true ∧ b ∈ bs) ↔
      Survives m c (visible m es) i t ∧ Has v m xs c (visible m es) b := by
  rw [complete _ _ _ _ _ _ _ ok b,← ((answer ..).mp ok).2.1,cutoff]

end Dogma.Redress.Delay.Register.Schedule
