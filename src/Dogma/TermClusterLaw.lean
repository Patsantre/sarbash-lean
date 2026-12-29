import Dogma.TermCluster

set_option autoImplicit false
namespace Dogma.Conditions.Relation.TermCluster

open Cluster (Layout Result others)



def Content (p : Annex) (b c : Bond) :=
  ((∀ n, p.alter ≠ some (b.key,n)) ∧ c = b) ∨
  ∃ n, p.alter = some (b.key,n) ∧ c = {b with units := n}

inductive Residue (p : Annex) : List Bond → List Bond → Prop where
  | nil : Residue p [] []
  | drop {b bs cs} : b.key ∈ p.drop → Residue p bs cs → Residue p (b::bs) cs
  | keep {b c bs cs} : b.key ∉ p.drop → Content p b c → Residue p bs cs →
      Residue p (b::bs) (c::cs)

theorem revise_iff (p b c) : revise p b = c ↔ Content p b c := by
  cases h : p.alter with
  | none => simp [revise, Content, h, eq_comm]
  | some pair =>
    obtain ⟨k,n⟩ := pair
    by_cases u : b.key = k
    · subst k
      simp [revise, Content, h, eq_comm]
    simp [revise, Content, h, u, Ne.symm u, eq_comm]

theorem remaining_iff (p bs cs) : remaining p bs = cs ↔ Residue p bs cs := by
  constructor
  · rintro rfl
    induction bs with
    | nil => exact .nil
    | cons b bs ih =>
      by_cases h : b.key ∈ p.drop
      · have e : remaining p (b::bs) = remaining p bs := by simp [remaining,h]
        rw [e]
        exact .drop h ih
      have e : remaining p (b::bs) = revise p b :: remaining p bs := by simp [remaining,h]
      rw [e]
      exact .keep h ((revise_iff ..).mp rfl) ih
  · intro h
    induction h with
    | nil => rfl
    | drop m _ ih => simp [remaining,m] at ih ⊢; exact ih
    | keep m eq _ ih =>
      rw [← (revise_iff ..).mpr eq, ← ih]
      simp [remaining,m]

theorem row_iff (p bs c) : c ∈ remaining p bs ↔
    ∃ b ∈ bs, b.key ∉ p.drop ∧ Content p b c := by
  simp [remaining, List.mem_map, List.mem_filter, revise_iff, and_assoc]


def Outcome (x : Layout) (a : Term) (w : Watch) (p : Annex) (r : Result) :=
  ((¬ ∃ z, Grounded a w z) ∧ r = ⟨none,some x.target,others x a.deal,none⟩) ∨
  ∃ z, Grounded a w z ∧
    ((a.changed = .endRight ∧ ∃ rows, Residue p (others x a.deal) rows ∧
      r = ⟨some z,none,rows,none⟩) ∨
     (a.changed = .endDeal ∧ r = ⟨some z,none,[],none⟩))

theorem extend_iff (x a w p r) (h : InScope x a p) :
    (∃ t, Cluster.Rule x a w t ∧ finish p t = r) ↔ Outcome x a w p r := by
  rcases h.1 with e | ⟨e,_⟩ <;>
    simp [Outcome, ← remaining_iff, Cluster.Rule, e, or_and_right, exists_or,
      and_assoc]
  all_goals
    refine or_congr (and_congr_right' eq_comm) ⟨?_,?_⟩
    · rintro ⟨_,⟨z,g,rfl⟩,rfl⟩
      exact ⟨z,g,rfl⟩
    · rintro ⟨z,g,rfl⟩
      exact ⟨_,⟨z,g,rfl⟩,rfl⟩

theorem run_iff (v x a w p d r) :
    run v x a w p d = some r ↔ Admissible v x a w p d ∧ Outcome x a w p r := by
  unfold run
  split
  · rename_i ok
    have h := (suitable_iff ..).mp ok
    simp [Option.map_eq_some]
    simp only [Admissible, Consent, h, true_and,
      Cluster.confirm_iff, signature_iff, ← extend_iff x a w p r h]
    simp [and_assoc, exists_and_left, show (d.forAnnex p).complete = d.complete from rfl]
  · rename_i no
    simp [Admissible, mt (suitable_iff ..).mpr no]

def residue (x : Layout) (a : Term) (p : Annex) :=
  if a.changed = .endDeal then [] else remaining p (others x a.deal)

theorem fired_iff (v x a w p d r z) :
    (run v x a w p d = some r ∧ r.cause = some z) ↔
    Admissible v x a w p d ∧ Grounded a w z ∧ r = ⟨some z,none,residue x a p,none⟩ := by
  rw [run_iff]
  constructor
  · rintro ⟨⟨ok,h⟩,eq⟩
    rcases h with ⟨_,rfl⟩ | ⟨t,g,(⟨k,bs,u,rfl⟩|⟨k,rfl⟩)⟩
    · contradiction
    · cases eq
      rw [← (remaining_iff ..).mpr u]
      exact ⟨ok,g,by simp [residue,k]⟩
    · cases eq
      exact ⟨ok,g,by simp [residue,k]⟩
  · rintro ⟨ok,g,rfl⟩
    refine ⟨⟨ok,Or.inr ⟨z,g,?_⟩⟩,rfl⟩
    rcases ok.1.1 with h | ⟨h,_⟩
    · exact Or.inl ⟨h,_,(remaining_iff ..).mp rfl,by simp [residue,h]⟩
    exact Or.inr ⟨h,by simp [residue,h]⟩

theorem pending_iff (v x a w p d r) :
    (run v x a w p d = some r ∧ r.cause = none) ↔
    Admissible v x a w p d ∧ (¬ ∃ z, Grounded a w z) ∧
      r = ⟨none,some x.target,others x a.deal,none⟩ := by
  rw [run_iff]
  constructor
  · rintro ⟨⟨ok,h⟩,eq⟩
    rcases h with before | ⟨_,_,(⟨_,_,_,rfl⟩|⟨_,rfl⟩)⟩
    · exact ⟨ok,before⟩
    all_goals contradiction
  · rintro ⟨ok,m,rfl⟩
    exact ⟨⟨ok,.inl ⟨m,rfl⟩⟩,rfl⟩

theorem none_iff (v x a w p d) : run v x a w p d = none ↔ ¬ Admissible v x a w p d := by
  constructor
  · intro bad ok
    cases e : trigger a w with
    | none =>
      have f := (Relation.pending_iff a w ok.2.2.2.2).mp e
      have q := ((pending_iff v x a w p d _).mpr ⟨ok,f,rfl⟩).1
      rw [bad] at q
      contradiction
    | some z =>
      have f := (trigger_iff a w z ok.2.2.2.2).mp e
      have q := ((fired_iff v x a w p d _ z).mpr ⟨ok,f,rfl⟩).1
      rw [bad] at q
      contradiction
  · intro no
    cases h : run v x a w p d with
    | none => rfl
    | some r => exact False.elim (no ((run_iff ..).mp h).1)

theorem substitution (v x a w p y t u q)
    (diff : Cluster.document x a w ≠ Cluster.document y t u ∨ p ≠ q) :
    run v x a w p (signed y t u q) = none := by
  apply (none_iff ..).mpr
  intro ok
  obtain ⟨b,c⟩ := fixedText _ _ _ _ _ _ _ _ ok.2.1
  exact diff.elim (fun h => h b) (fun h => h c)

theorem exactTime (v x a w p d r z) (h : run v x a w p d = some r)
    (e : r.cause = some z) :
    Grounded a w z ∧ a.effective.through z.time = true ∧
    z.time.through w.stop = true ∧ z.time.through w.now = true := by
  obtain ⟨ok,g,_⟩ := (fired_iff ..).mp ⟨h,e⟩
  exact ⟨g,moment a w z ok.2.2.2.2 g⟩



def presence (a : Term) (w : Watch) : Option Evidence :=
  if a.effective.through w.stop && Trace.ordered (through w.entries w.cut)
  then some (Window.found (occurred a w.entries w.cut) w.full) else none

theorem presence_iff (a w b) :
    (∃ e, presence a w = some e ∧ e.allows b = true) ↔
    a.effective.through w.stop = true ∧ Trace.Admissible (through w.entries w.cut) ∧
    w.full ≠ .conflict ∧ ((∃ i, Hit a w i) → b = true) ∧
    (w.full = .yes → (b = true ↔ ∃ i, Hit a w i)) := by
  have eq (q t : Bool) : q = t ↔ (q = true ↔ t = true) := by
    cases q <;> cases t <;> decide
  unfold presence
  split
  · rename_i h
    simp only [Bool.and_eq_true, Trace.ordered_iff] at h
    simp [h.1,h.2,Window.possible,eq b (occurred a w.entries w.cut),observed_iff]
  · rename_i h
    simp only [Bool.and_eq_true, Trace.ordered_iff] at h
    exact iff_of_false (by simp) (fun k => h ⟨k.1,k.2.1⟩)

theorem incomplete (v x a w p d) (h : w.full ≠ .yes) :
    run v x a w p d = none :=
  (none_iff ..).mpr (fun ok => h ok.2.2.2.2.2.1)

end Dogma.Conditions.Relation.TermCluster
