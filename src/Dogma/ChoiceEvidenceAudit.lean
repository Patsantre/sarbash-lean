import Dogma.ChoiceEvidence
set_option autoImplicit false
namespace Dogma.RefundDoubt.IndependentFacts
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases
open Bundle (Rated)


def excluded (v i s q f ys) :=
  (priorCases v s q f ys).filter (fun xs => decide (xs ∉ confirmed v i s q f ys))

theorem excluded_iff (v i s q f ys xs) :
    xs ∈ excluded v i s q f ys ↔ Possible v s q f ys xs ∧ ¬ Eligible v i s q f ys xs := by
  simp [excluded,List.mem_filter,priorCases_iff,confirmed_iff]

def allAt (v i s q f ys) :=
  !(priorCases v s q f ys).isEmpty && (excluded v i s q f ys).isEmpty

theorem populated {α : Type} (as : List α) :
    as.isEmpty = false ↔ ∃ x, x ∈ as := by
  cases as with
  | nil => simp [List.isEmpty]
  | cons x xs => simp [List.isEmpty]; exact ⟨x, by simp⟩

theorem vacant {α : Type} (as : List α) :
    as.isEmpty = true ↔ ∀ x, x ∉ as := by
  cases as with
  | nil => simp [List.isEmpty]
  | cons x xs => simp [List.isEmpty]; exact ⟨x, by simp⟩

theorem allAt_iff (v i s q f ys) :
    allAt v i s q f ys = true ↔ (∃ xs, Possible v s q f ys xs) ∧
      ∀ xs, Possible v s q f ys xs → Eligible v i s q f ys xs := by
  simp [allAt,populated,vacant,excluded_iff,priorCases_iff]

def certain (v i s q) :=
  match frame .separate i s q with
  | none => false
  | some f => !(Inbox.options s).isEmpty && (Inbox.options s).all (allAt v i s q f)

def Complete (v i s q) :=
  ∃ f, Ready .separate i s q f ∧ (∃ ys, Admissible s ys) ∧
    ∀ ys, Admissible s ys → ((∃ xs, Possible v s q f ys xs) ∧
      ∀ xs, Possible v s q f ys xs → Eligible v i s q f ys xs)

theorem certain_iff (v i s q) : certain v i s q = true ↔ Complete v i s q := by
  unfold certain Complete
  cases e : frame .separate i s q <;>
    simp [← frame_iff,e,populated,List.all_eq_true,options_iff,allAt_iff]

def check (v : Bases.Reading) (i : Request) (s : Packet) (q : Question)
    (g : Option Gap) (j : EventId) :=
  if (branches i q g).all (fun k => certain v k s q) then calculate v i s q g j else none

theorem check_iff (v i s q g j a) :
    check v i s q g j = some a ↔ a.source = j ∧ Independent v i s q g a ∧
      ∀ k ∈ branches i q g, Complete v k s q := by
  unfold check
  split <;> rename_i h <;> simp only [List.all_eq_true,certain_iff] at h <;>
    simp [h,calculate_iff]
  exact fun _ _ => h

theorem sameFrame {i s q f p}
    (u : Ready .separate i s q f) (w : Ready .separate i s q p) : f = p :=
  Option.some.inj (((frame_iff ..).mpr u).symm.trans ((frame_iff ..).mpr w))

theorem every {v i s q f ys xs}
    (h : Complete v i s q) (j : Ready .separate i s q f)
    (b : Admissible s ys) (c : Possible v s q f ys xs) : Eligible v i s q f ys xs := by
  obtain ⟨p,u,_,a⟩ := h
  obtain rfl := sameFrame j u
  exact (a ys b).2 xs c

theorem robust {v i s q g j a} (result : check v i s q g j = some a)
    {k f ys xs} (m : k ∈ branches i q g) (r : Ready .separate k s q f)
    (b : Admissible s ys) (c : Possible v s q f ys xs) :
    Fits v k s q ⟨f,ys,xs⟩ ∧ ∃ x ∈ xs, Matches v s q ⟨f,ys,xs⟩ x a := by
  obtain ⟨_,indep,all⟩ := (check_iff ..).mp result
  obtain ⟨⟨d,hd⟩,agree⟩ := indep.2 k m
  obtain ⟨p,id⟩ := every (all k m) r b c
  have u : Fits v k s q ⟨f,ys,xs⟩ := by
    obtain rfl := sameFrame hd.ready r
    exact ⟨hd.ready,hd.whole,b,p,hd.plan,hd.range,id⟩
  exact ⟨u,agree _ u⟩

theorem blocked {v i s q g k f ys xs} (m : k ∈ branches i q g)
    (r : Ready .separate k s q f) (b : Admissible s ys)
    (loss : xs ∈ excluded v k s q f ys) (j : EventId) : check v i s q g j = none := by
  obtain ⟨possible,denied⟩ := (excluded_iff ..).mp loss
  cases e : check v i s q g j with
  | none => rfl
  | some a =>
    have u := (check_iff ..).mp e
    exact (denied (every (u.2.2 k m) r b possible)).elim

end Dogma.RefundDoubt.IndependentFacts
