import Dogma.AwardMaximum



set_option autoImplicit false
namespace Dogma.Injury.Selection.Awards.Ways
open Obligations.Penalty (DamagesRule)
open Obligations.Damages.PenaltyRecovery (Remedy Kind)

def possible (v lock t s b x src e a n) :=
  if ready t s b x src e a then
    (plans lock t s b x src).filter (fun r => compatible v r a b x.what.remedy n)
  else []

theorem history (v lock t s b x src e a n r) :
    r ∈ possible v lock t s b x src e a n ↔
    ready t s b x src e a=true ∧
    (∃ k ∈ types t.obligation src, r ∈ pick lock t x.time s (b.filterMap action++[x]) k) ∧
    Trace.Admissible (b.filterMap action++[x]) ∧ t.stamp.through x.time=true ∧ x.time.through s=true ∧
    (∀ w ∈ b, checked v r a b w=true) ∧ strict v r a b x.what.remedy n=true := by
  rw [possible,Price.on]
  simp only [List.mem_filter,plans,right,compatible,List.all_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨q,⟨d,t,u,r⟩,y,z⟩
    exact ⟨q,r,d,t,u,y,z⟩
  rintro ⟨q,r,d,t,u,y,z⟩
  exact ⟨q,⟨d,t,u,r⟩,y,z⟩

theorem agreement (v lock t s b x src e a n) :
    resolve v lock t s b x src e a n=true ↔
    plans lock t s b x src≠[] ∧
    ∀ r ∈ plans lock t s b x src, r ∈ possible v lock t s b x src e a n := by
  rw [resolves]
  simp only [possible,Price.on,List.mem_filter,compatible,List.all_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨h,u,g⟩
    exact ⟨u,fun r i => ⟨h,i,g r i⟩⟩
  rintro ⟨u,g⟩
  have p : ∃ r, r ∈ plans lock t s b x src := by
    cases d : plans lock t s b x src with
    | nil => exact False.elim (u d)
    | cons r rs => exact ⟨r,List.mem_cons_self ..⟩
  obtain ⟨r,l⟩ := p
  exact ⟨(g r l).1,u,fun q i => (g q i).2.2⟩

theorem onlyOne (lock t u s xs r) (p : r ∈ pick lock t u s xs .alternative) :
    (r=.choosePenalty ∧ permits r .penalty=true ∧ permits r .damages=false) ∨
    (r=.chooseLoss ∧ permits r .penalty=false ∧ permits r .damages=true) := by
  obtain ⟨m,_,h⟩ := (choices ..).mp p
  cases m with
  | none => simp [alternatives] at h;rcases h with rfl|rfl <;> decide
  | some k =>
    cases k <;> simp [alternatives] at h <;> subst r <;> decide

theorem forBoth (r) :
    permits r .penalty=true ∧ permits r .damages=true ↔ r=.offset ∨ r=.cumulative := by
  cases r <;> decide

theorem sameTerms (v lock t s b x) (src : Source) (e a n) (i j) :
    possible v lock t s b x (some {src with basis:=.law i}) e a n =
    possible v lock t s b x (some {src with basis:=.clause j}) e a n := rfl

theorem confirmed (v lock t s b x) (src : Source) (e a n r)
    (z : src.deal=t.obligation.deal) (p : src.affected=t.obligation.key) (u : src.applies=.yes)
    (h : r ∈ possible v lock t s b x (some src) e a n) :
    r ∈ pick lock t x.time s (b.filterMap action++[x]) src.form ∧
      permits r x.what.remedy=true := by
  obtain ⟨_,⟨k,m,w⟩,_,_,_,_,y⟩ := (history ..).mp h
  have eq : k=src.form := by simpa [types,z,p,u,show Evidence.yes.options=[true] by rfl] using m
  exact ⟨eq ▸ w,(extended _ _ _ _ _ _ y).1⟩
end Dogma.Injury.Selection.Awards.Ways
