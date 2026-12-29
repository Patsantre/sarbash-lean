import Dogma.AbstainChoiceEffect



set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Dogma.Alternative.Abstain.Together

def agree {α : Type} [DecidableEq α] : List α → Option α
  | [] => none
  | y::ys => if ys.all (fun v => v==y) then some y else none

theorem agree_iff {α : Type} [DecidableEq α] (vs : List α) (a : α) :
    agree vs=some a ↔ (∃ p,p∈vs) ∧ ∀ p∈vs,p=a := by
  cases vs with
  | nil => simp [agree]
  | cons x xs =>
    rw [agree,ite_some_none_eq_some,List.all_eq_true]
    constructor
    · rintro ⟨h,rfl⟩
      refine ⟨⟨x,.head _⟩,?_⟩
      intro p m
      exact (List.mem_cons.mp m).elim id (fun i => (beq_iff_eq ..).mp (h _ i))
    · rintro ⟨_,h⟩
      have e := h x (.head _)
      exact ⟨fun p m => (beq_iff_eq ..).mpr ((h p (.tail _ m)).trans e.symm),e⟩

theorem mapAgree {α β : Type} [DecidableEq β] (ps : List α) (f : α → β) (a : β) :
    agree (ps.map f)=some a ↔ (∃ p,p∈ps) ∧ ∀ p∈ps,f p=a := by
  rw [agree_iff]
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    obtain ⟨p,m,_⟩ := List.mem_map.mp v
    exact ⟨⟨p,m⟩,fun q n => h _ (List.mem_map.mpr ⟨q,n,rfl⟩)⟩
  rintro ⟨⟨p,m⟩,h⟩
  refine ⟨⟨_,List.mem_map.mpr ⟨p,m,rfl⟩⟩,?_⟩
  intro b i
  obtain ⟨q,n,rfl⟩ := List.mem_map.mp i
  exact h q n

theorem conflict {α β : Type} [DecidableEq β] (ps : List α) (f : α → β)
    (m : ∃ p,p∈ps) :
    agree (ps.map f)=none ↔ ∃ p∈ps, ∃ q∈ps,f p≠f q := by
  constructor
  · intro h
    obtain ⟨p,b⟩ := m
    apply Classical.byContradiction
    intro bad
    have y : agree (ps.map f)=some (f p) := by
      refine (mapAgree ..).mpr ⟨⟨p,b⟩,?_⟩
      exact fun q i => Classical.byContradiction fun n => bad ⟨q,i,p,b,n⟩
    rw [h] at y
    contradiction
  rintro ⟨p,b,q,c,neq⟩
  cases h : agree (ps.map f) with
  | none => rfl
  | some x =>
    have v := ((mapAgree ..).mp h).2
    exact (neq ((v p b).trans (v q c).symm)).elim

structure Subject where
  when : Moment
  who : Person
  which : Act
  deriving Repr, DecidableEq

def actor (r : Parts.Rules) : Pick → Person
  | .regular x => x.what.actor
  | .silent _ _ => r.a.d

def subject (r : Parts.Rules) (p : Pick) : Subject := ⟨p.time,actor r p,p.act⟩

variable (h : History) (t : Moment) (r : Parts.Rules) (g : Parts.Trigger) (xs : List Event)

def earliests :=
  let ps := candidates h t r g xs
  ps.filter fun p => ps.all (fun q => p.time.through q.time)

def Leading (p : Pick) :=
  Candidate h t r g xs p ∧ ∀ q,Candidate h t r g xs q → p.time.through q.time=true

theorem leads (p) : p∈earliests h t r g xs ↔ Leading h t r g xs p := by
  simp only [earliests,Leading,List.mem_filter,List.all_eq_true,candidates_iff]

theorem readyActor (p) (m : Candidate h t r g xs p) :
    actor r p=beforeChoice r.view.reading r.a p.time := by
  cases p with
  | regular x => exact (Parts.authorized _ _ _ m.2).1
  | silent u i => exact m.2.2.2.2.2.2.1.symm

theorem equalTime {p q} (i : Leading h t r g xs p) (j : Leading h t r g xs q) :
    p.time=q.time ∧ actor r p=actor r q := by
  have a := i.2 _ j.1
  have b := j.2 _ i.1
  have e : p.time=q.time := by
    simp only [Moment.through_iff] at a b
    cases l : p.time; cases m : q.time
    simp only [l,m] at a b
    simp only [Moment.mk.injEq]
    omega
  exact ⟨e,by rw [readyActor _ _ _ _ _ p i.1,readyActor _ _ _ _ _ q j.1,e]⟩

theorem atFront (p) (i : First h t r g xs p) :
    Leading h t r g xs p ∧ ∀ q, Leading h t r g xs q → q=p := by
  constructor
  · refine ⟨i.1,?_⟩
    intro q c
    rcases i.2 q c with rfl|e
    · simp [Moment.through]
    simp only [Moment.through_iff,Moment.before_iff] at e ⊢
    omega
  intro q j
  rcases i.2 q j.1 with e|e
  · exact e
  have b := j.2 p i.1
  simp only [Moment.through_iff,Moment.before_iff] at e b
  omega

theorem extended (u) (old : Parts.Frame r t xs) (le : t.through u=true)
    (later : Parts.Frame r u xs) (p) (a : Leading h t r g xs p) :
    ∀ q, Leading h u r g xs q ↔ Leading h t r g xs q := by
  have now := (prefix_iff h t r g xs u p old le later).mp a.1
  intro q
  constructor
  · intro k
    have v := Moment.inclusive (k.2 _ now.1) now.2
    exact ⟨(prefix_iff h t r g xs u q old le later).mpr ⟨k.1,v⟩,
       fun y i => k.2 y ((prefix_iff h t r g xs u y old le later).mp i).1⟩
  intro k
  have v := (prefix_iff h t r g xs u q old le later).mp k.1
  refine ⟨v.1,?_⟩
  intro y i
  by_cases early : y.time.through t=true
  · exact k.2 y ((prefix_iff h t r g xs u y old le later).mpr ⟨i,early⟩)
  have m := v.2
  simp only [Moment.through_iff] at early m ⊢
  omega

end Dogma.Alternative.Abstain.Together
