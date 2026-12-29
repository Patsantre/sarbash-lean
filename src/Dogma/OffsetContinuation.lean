import Dogma.OffsetCourseTrials
set_option autoImplicit false
namespace Dogma.Offset.Register.Audit.Extend

def prepend (ls : List Line) (v : Roll) := {v with lines:=ls++v.lines}

def resume (m : Copies) (r : Registry) (p : Policy) (v : Roll) (ys : List Event) :=
  match v.failure with
  | some _ => v
  | none => prepend v.lines (advance m r p v.ledger ys)

theorem append (m r p s xs ys) :
    advance m r p s (xs++ys)=resume m r p (advance m r p s xs) ys := by
  induction xs generalizing s with
  | nil => simp [advance,resume,prepend]
  | cons e es ih =>
    cases ok : row m r p s e with
    | error h => simp [advance,ok,resume]
    | ok l =>
      rw [List.cons_append,advance,ok]
      simp only [ih,advance,ok]
      cases advance m r p (apply s l.action) es with
      | mk z ls bad => cases bad <;> rfl

def Preserves (s z : Ledger) :=
  ∀ i, s.money i ≤ z.money i ∧ s.offset i ≤ z.offset i ∧ (s.seen i=true → z.seen i=true)

theorem growth (m r p s xs) : Preserves s (advance m r p s xs).ledger := by
  induction xs generalizing s with
  | nil => exact fun _ => ⟨Nat.le_refl _,Nat.le_refl _,id⟩
  | cons e es ih =>
    rw [advance]
    cases row m r p s e with
    | error => exact fun _ => ⟨Nat.le_refl _,Nat.le_refl _,id⟩
    | ok l =>
      intro i
      have u := increases s l.action i
      have v := ih (apply s l.action) i
      exact ⟨Nat.le_trans u.1 v.1,Nat.le_trans u.2.1 v.2.1,fun h => v.2.2 (u.2.2 h)⟩

theorem continued (m r p v ys) :
    (∃ ls, (resume m r p v ys).lines=v.lines++ls) ∧
    Preserves v.ledger (resume m r p v ys).ledger ∧
    (v.failure ≠ none → resume m r p v ys=v) := by
  unfold resume
  cases v.failure with
  | none => exact ⟨⟨_,rfl⟩,growth m r p v.ledger ys,by simp⟩
  | some => exact ⟨⟨[],by simp⟩,fun _ => ⟨Nat.le_refl _,Nat.le_refl _,id⟩,fun _ => rfl⟩

theorem anyCut (m r p es t u later) (le : Moment.through t u=true)
    (ok : explainAll m r p es u=some later) :
    ∃ early ys, explainAll m r p es t=some early ∧
      through es u=through es t++ys ∧ later=resume m r p early ys ∧
      (∃ ls, later.lines=early.lines++ls) ∧ Preserves early.ledger later.ledger ∧
      (early.failure ≠ none → later=early) := by
  obtain ⟨ad,course⟩ := (complete ..).mp ok
  have part := initial _ t ad
  rw [cuts es t u le] at part
  obtain ⟨a,ys,eq⟩ := part
  have ext := (advance_iff ..).mpr course
  rw [eq,append] at ext
  subst later
  exact ⟨_,ys,(complete ..).mpr ⟨a,(advance_iff ..).mp rfl⟩,eq,rfl,continued ..⟩

namespace Tests
open Dogma.Offset.Register.Tests Audit.Trial

def bad := sample (some {stated with sent:=⟨1,1⟩})
def z := receipt 43 132 4 1

theorem extendTrace :
    summary source {} [x,q,z] bad ⟨2,1⟩=some ([first],3,0,false,none) ∧
    summary source {} [x,q,z] bad ⟨3,1⟩=trouble (.wrongTime 132) ∧
    summary source {} [x,q,z] bad ⟨4,1⟩=trouble (.wrongTime 132) ∧
    summary source {} [x,q,z] (sample none) ⟨4,1⟩=trouble (.absent 132) ∧
    summary source {} [x,q,{z with uid:=42}] bad ⟨4,1⟩=none ∧
    summary source {} [x,q,z] (sample (some stated)) ⟨4,1⟩=
      some ([first,⟨42,.net 32 10 20 2,none⟩,⟨43,.duplicate,none⟩],5,0,true,none) := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Offset.Register.Audit.Extend
