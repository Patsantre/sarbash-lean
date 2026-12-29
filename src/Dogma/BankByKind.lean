import Dogma.GuaranteeSubject
import Dogma.Knowledge
import Dogma.Reserve



set_option autoImplicit false
namespace Dogma.Guarantee.BankByKind


def qualify : Reserve.Thing → Option Asset
  | .money k => some (.money k)
  | .shares k => some (.shares k)
  | .bonds k => some (.bonds k)
  | .goods k => some (.genericGoods k)
  | .otherSecurity _ | .individual _ => none

theorem scope (t : Reserve.Thing) (a : Asset) :
    qualify t=some a ↔ ∃ k,
      (t=.money k ∧ a=.money k) ∨ (t=.shares k ∧ a=.shares k) ∨
      (t=.bonds k ∧ a=.bonds k) ∨ (t=.goods k ∧ a=.genericGoods k) := by
  cases t <;> simp [qualify,exists_or,eq_comm]

theorem outside (t : Reserve.Thing) :
    qualify t=none ↔ ∃ k, t=.otherSecurity k ∨ t=.individual k := by
  cases t <;> simp [qualify,exists_or]

inductive Mode where
  | ordinary | adapt | unknown | conflict
  deriving Repr, DecidableEq





structure Scheme (R F : Type) where
  uses : R → List F
  facts : Asset → F → Evidence

namespace Scheme
variable {R F : Type} (s : Scheme R F) (a : Asset) (r : R)


def needs : List F := if Unified.monetary a then [] else s.uses r

def route : Mode :=
  let xs := s.needs a r
  if xs.any (fun i => s.facts a i == .conflict) then .conflict
  else if xs.any (fun i => s.facts a i == .no) then .adapt
  else if xs.all (fun i => s.facts a i == .yes) then .ordinary
  else .unknown

def Clear : Prop := ∀ i ∈ s.needs a r, s.facts a i ≠ .conflict
def Obstacle : Prop := ∃ i ∈ s.needs a r, s.facts a i = .no
def Direct : Prop := ∀ i ∈ s.needs a r, s.facts a i = .yes

theorem ordinary_iff : s.route a r=.ordinary ↔ s.Direct a r := by
  simp only [route,List.all_eq_true,List.any_eq_true,beq_iff_eq,Direct]
  split
  · next h =>
    obtain ⟨i,m,b⟩ := h
    exact iff_of_false (by decide) (fun e => by have := (e i m).symm.trans b; contradiction)
  split
  · next h =>
    obtain ⟨i,m,b⟩ := h
    exact iff_of_false (by decide) (fun e => by have := (e i m).symm.trans b; contradiction)
  split <;> simp_all

theorem adapt_iff : s.route a r=.adapt ↔ s.Clear a r ∧ s.Obstacle a r := by
  simp only [route,List.any_eq_true,beq_iff_eq,Clear,Obstacle]
  split
  · next h =>
    obtain ⟨i,m,b⟩ := h
    exact iff_of_false (by decide) (fun e => e.1 i m b)
  · next h =>
    have c : ∀ i ∈ s.needs a r, s.facts a i ≠ .conflict :=
      fun i m b => h ⟨i,m,b⟩
    split <;> simp_all
    split <;> simp <;> assumption

theorem conflict_iff :
    s.route a r=.conflict ↔ ∃ i ∈ s.needs a r, s.facts a i=.conflict := by
  simp only [route,List.any_eq_true,beq_iff_eq]
  split
  · simp_all
  · next h => simp only [h]; split <;> simp; split <;> simp


def Allows (w : F → Bool) : Prop :=
  ∀ i ∈ s.needs a r, (s.facts a i).allows (w i)=true
def Fits (w : F → Bool) : Prop := ∀ i ∈ s.needs a r, w i=true

theorem possible : (∃ w, s.Allows a r w) ↔ s.Clear a r := by
  constructor
  · rintro ⟨w,h⟩ i m e
    have z := h i m
    rw [e] at z
    contradiction
  · intro h
    refine ⟨fun i => s.facts a i == .yes,fun i m => ?_⟩
    have := h i m
    cases k : s.facts a i <;> simp_all [Evidence.allows]

theorem unknown_iff :
    s.route a r=.unknown ↔
      (∃ w, s.Allows a r w ∧ s.Fits a r w) ∧
      (∃ w, s.Allows a r w ∧ ¬s.Fits a r w) := by
  simp only [route,List.any_eq_true,List.all_eq_true,beq_iff_eq]
  constructor
  · intro h
    split at h
    · contradiction
    next c =>
      split at h
      · contradiction
      next b =>
        split at h
        · contradiction
        next d =>
          have ok (i : F) (m : i ∈ s.needs a r) :
              s.facts a i=.yes ∨ s.facts a i=.unknown := by
            cases k : s.facts a i with
            | no => exact (b ⟨i,m,k⟩).elim
            | conflict => exact (c ⟨i,m,k⟩).elim
            | _ => simp
          refine ⟨⟨fun _ => true,?_,fun _ _ => rfl⟩,⟨fun i => s.facts a i == .yes,?_,?_⟩⟩
          · intro i m
            rcases ok i m with k|k <;> rw [k] <;> rfl
          · intro i m
            rcases ok i m with k|k <;> simp [k,Evidence.allows]
          · exact fun all => d (fun i m => eq_of_beq (all i m))
  · rintro ⟨⟨w,h,t⟩,⟨v,hv,f⟩⟩
    split
    · next c =>
      obtain ⟨i,m,k⟩ := c
      exact ((s.possible a r).mp ⟨w,h⟩ i m k).elim
    split
    · next b =>
      obtain ⟨i,m,k⟩ := b
      have u := h i m
      rw [t i m,k] at u
      contradiction
    split
    · next d =>
      apply False.elim
      apply f
      intro i m
      have u := hv i m
      rw [d i m] at u
      exact u
    rfl



theorem certain_iff :
    s.route a r=.ordinary ↔
      (∃ w, s.Allows a r w) ∧ ∀ w, s.Allows a r w → s.Fits a r w := by
  rw [ordinary_iff]
  constructor
  · intro h
    refine ⟨⟨fun _ => true,?_⟩,?_⟩
    · intro i m
      rw [h i m]
      rfl
    · intro w ok i m
      have v := ok i m
      rw [h i m] at v
      exact v
  · rintro ⟨someWorld,all⟩
    have low : s.Allows a r (fun i => s.facts a i == .yes) := by
      intro i m
      have := (s.possible a r).mp someWorld i m
      cases k : s.facts a i <;> simp_all [Evidence.allows]
    exact fun i m => eq_of_beq (all _ low i m)

theorem necessary_iff :
    s.route a r=.adapt ↔
      (∃ w, s.Allows a r w) ∧ ∀ w, s.Allows a r w → ¬s.Fits a r w := by
  rw [adapt_iff,possible]
  apply and_congr_right
  intro clear
  constructor
  · rintro ⟨i,m,negative⟩ w ok fits
    have h := ok i m
    rw [fits i m,negative] at h
    contradiction
  · intro all
    by_cases block : s.Obstacle a r
    · exact block
    have high : s.Allows a r (fun _ => true) := by
      intro i m
      have nc := clear i m
      have no : s.facts a i ≠ .no := fun h => block ⟨i,m,h⟩
      cases k : s.facts a i <;> simp_all [Evidence.allows]
    exact (all _ high (fun _ _ => rfl)).elim



def preview (s : Scheme R F) (t : Reserve.Thing) (r : R) : Option Mode :=
  (qualify t).map fun a => s.route a r

theorem preview_iff (s : Scheme R F) (t : Reserve.Thing) (r : R) (m : Mode) :
    s.preview t r=some m ↔ ∃ a, qualify t=some a ∧ s.route a r=m := by
  simp only [preview,Option.map_eq_some']



def applyRule {X Y : Type} (op : R → Asset → X → Y) (x : X) : Option Y :=
  if s.route a r=.ordinary then some (op r a x) else none

theorem apply_iff {X Y : Type} (op : R → Asset → X → Y) (x : X) (y : Y) :
    s.applyRule a r op x=some y ↔
      ((∃ c, a=.money c) ∨ ∀ i ∈ s.uses r, s.facts a i=.yes) ∧ op r a x=y := by
  have k : s.Direct a r ↔ ((∃ c, a=.money c) ∨ ∀ i ∈ s.uses r, s.facts a i=.yes) := by
    rw [← Unified.currency]
    cases h : Unified.monetary a <;> simp [Direct,needs,h]
  rw [← k,← ordinary_iff]
  unfold applyRule
  split <;> simp_all

end Scheme
end Dogma.Guarantee.BankByKind
