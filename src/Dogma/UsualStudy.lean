import Dogma.UsualRegister
set_option autoImplicit false
namespace Dogma.Usual
open Origin

structure Findings where
  obligations : Nat
  conduct : Option Evidence
  singleActs : Nat
  maker : Option Evidence
  deriving Repr, DecidableEq

def summarize (xs : List Case) : Findings :=
  ⟨xs.length,assess xs direct,(single xs).length,assess (single xs) self⟩

def study (v : Reading) (xs : List Case) :=
  if valid v xs then some (summarize xs) else none

theorem outcome (v xs r) :
    study v xs=some r ↔ Admissible v xs ∧ summarize xs=r := by
  simp [study,valid_iff]

theorem consistent (v xs) :
    (∃ r, study v xs=some r) ↔ Admissible v xs := by simp [outcome]

def endorses (t : Option Evidence) (b : Bool) :=
  ∃ q, t=some q ∧ q.allows b=true

theorem actions {v xs r} (h : study v xs=some r) b :
    endorses r.conduct b ↔
    xs≠[] ∧ ∃ p, completion xs direct p ∧
      decide (xs.length < 2 * (xs.filter p).length)=b := by
  rw [←((outcome ..).mp h).2]
  simpa [endorses,summarize,greater,cardinal] using allowed xs direct b

def boundMaker (x : Case) := x.maker == some x.debt.debtor

theorem known {v xs} (g : Admissible v xs) :
    ∀ x∈single xs, self x=some (boundMaker x) := by
  intro x m
  obtain ⟨_,a,e,u⟩ := observed g m
  rw [u]
  apply congrArg some
  apply Bool.eq_iff_iff.mpr
  rw [boundMaker,e,beq_iff_eq,beq_iff_eq,Option.some.injEq]
  exact eq_comm

theorem noGuess {v xs p} (g : Admissible v xs) (t : completion (single xs) self p) :
    (single xs).filter p=(single xs).filter boundMaker := by
  have e : ∀ x∈single xs, p x=boundMaker x := fun x m => t x m _ (known g x m)
  generalize single xs = ys at e ⊢
  clear t
  induction ys with
  | nil => rfl
  | cons x ys ih =>
    have j := ih (fun z m => e z (List.mem_cons_of_mem x m))
    simp [List.filter,e x (by simp),j]

theorem makers {v xs r} (h : study v xs=some r) b :
    endorses r.maker b ↔
    single xs≠[] ∧ decide ((single xs).length < 2 * ((single xs).filter boundMaker).length)=b := by
  obtain ⟨g,rfl⟩ := (outcome ..).mp h
  unfold endorses
  change (∃ q, assess (single xs) self=some q ∧ q.allows b=true) ↔ _
  rw [allowed]
  constructor
  · rintro ⟨u,p,t,z⟩
    rw [greater,cardinal,noGuess g t] at z
    exact ⟨u,z⟩
  · rintro ⟨u,z⟩
    refine ⟨u,boundMaker,?_,?_⟩
    · intro x m c t
      exact Option.some.inj ((known g x m).symm.trans t)
    · rw [greater,cardinal]; exact z




theorem combined {v xs r} (h : study v xs=some r) a b :
    endorses r.conduct a ∧ endorses r.maker b ↔
    xs≠[] ∧ single xs≠[] ∧ ∃ p, completion xs direct p ∧
      (∀ x∈single xs, p x=true ∧ self x=some (boundMaker x)) ∧
      greater xs p=a ∧ greater (single xs) boundMaker=b := by
  have g := ((outcome ..).mp h).1
  rw [actions h,makers h]
  simp only [greater,cardinal]
  constructor
  · rintro ⟨⟨u,p,s,t⟩,w,j⟩
    exact ⟨u,w,p,s,fun x m =>
      ⟨s x ((single_iff ..).mp m).1 true (observed g m).1,known g x m⟩,t,j⟩
  · rintro ⟨u,w,p,s,_,t,j⟩
    exact ⟨⟨u,p,s,t⟩,w,j⟩

end Dogma.Usual
