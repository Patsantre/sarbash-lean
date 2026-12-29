import Dogma.PluralRequests


set_option autoImplicit false
set_option maxHeartbeats 4700000
namespace Dogma.Plural.External.Schedule
open Active

def Same (a : FileAt) (d : Person) (t u : Moment) (es fs : List Letter) :=
  ∀ e,(e∈es ∧ live a d t e=true) ↔ (e∈fs ∧ live a d u e=true)

theorem targets (a d t u es fs v) (h : Same a d t u es fs) :
    target v a d t es=target v a d u fs := by
  have g : free a d t es=free a d u fs := by
    have b : es.any (live a d t)=true ↔ fs.any (live a d u)=true := by
      simp only [List.any_eq_true]
      exact exists_congr h
    unfold free
    cases p : es.any (live a d t) <;> cases q : fs.any (live a d u) <;> simp [p,q] at b ⊢
  have c (j) : j∈candidates v a d t es ↔ j∈candidates v a d u fs := by
    have b (e : Letter) : (∃ w∈es,live a d t w=true ∧ w.time.earlier e.time=true) ↔
        (∃ w∈fs,live a d u w=true ∧ w.time.earlier e.time=true) := by
      simp only [←and_assoc]
      exact exists_congr (fun w => and_congr (h w) Iff.rfl)
    simp only [chosen_iff,b]
    apply exists_congr;intro e
    constructor
    · rintro ⟨m,q,l,r⟩
      exact ⟨((h e).mp ⟨m,l⟩).1,q,((h e).mp ⟨m,l⟩).2,r⟩
    rintro ⟨m,q,l,r⟩
    exact ⟨((h e).mpr ⟨m,l⟩).1,q,((h e).mpr ⟨m,l⟩).2,r⟩
  have y (i) : target v a d t es=.only i ↔ target v a d u fs=.only i := by
    simp only [claimant,c,g]
  have z : target v a d t es=.choice ↔ target v a d u fs=.choice := by
    simp only [voluntary,←free_iff,g]
  cases l : target v a d t es with
  | choice => exact ((z.mp l).symm)
  | only j => exact ((y j).mp l).symm
  | contested =>
    cases r : target v a d u fs with
    | choice => have s := z.mpr r;rw [l] at s;contradiction
    | only j => have s := (y j).mpr r;rw [l] at s;contradiction
    | contested => rfl

theorem earlierLetters (t es fs zs) (h : Order.Prior t (es++fs) zs) :
    ∃ ys us,Order.Prior t es ys ∧ Order.Prior t fs us ∧ zs=ys++us := by
  induction es generalizing zs with
  | nil => exact ⟨[],zs,.nil,h,rfl⟩
  | cons e es ih =>
    rw [List.cons_append] at h
    cases h with
    | keep a =>
      obtain ⟨ys,us,b,c,rfl⟩ := ih _ a
      exact ⟨_,us,.keep b,c,rfl⟩
    | defer m a =>
      obtain ⟨ys,us,b,c,rfl⟩ := ih _ a
      exact ⟨ys,us,.defer m b,c,rfl⟩

theorem presentLetter (t es fs) (h : Order.Prior t es fs) (e : Letter) (m : e∈es)
    (d : e.time≠t) : e∈fs := by
  induction h with
  | nil => cases m
  | keep _ ih => exact List.mem_cons.mpr ((List.mem_cons.mp m).imp_right ih)
  | defer k _ ih =>
    rcases List.mem_cons.mp m with rfl|a
    · exact False.elim (d k)
    exact ih a

theorem thenAllowed (x ps es t fs d) (h : Permitted x ps es) (p : Order.Prior t es fs) :
    Window.Allow (point x d t) ps (fs.filter (live x.c.atDebt d (after t))) := by
  induction h generalizing fs with
  | nil => cases p;exact .nil
  | skip _ ih => exact .skip (ih _ p)
  | @choose a as ys r k _ ih =>
    cases p with
    | defer _ b => exact .skip (ih _ b)
    | keep b =>
      rw [List.filter_cons]
      split
      · rename_i l
        exact .choose ⟨k.1,k.2.1,k.2.2.1,k.2.2.2.1,l⟩ (ih _ b)
      exact .skip (ih _ b)

theorem restrict (x : History) (d t es fs v) :
    target v x.c.atDebt d (after t) (es++fs)=
    target v x.c.atDebt d (after t) (es++fs.filter (live x.c.atDebt d (after t))) := by
  apply targets
  intro e
  simp only [Window.member,List.mem_filter]
  cases live x.c.atDebt d (after t) e <;> simp
end Dogma.Plural.External.Schedule
