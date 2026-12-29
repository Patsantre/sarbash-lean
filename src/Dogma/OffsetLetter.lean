import Dogma.OffsetCut
import Dogma.CessionObjections
set_option autoImplicit false

namespace Dogma.Offset.Cut
open Cession



structure Mailbox where
  box : Mail.Box
  complete : Bool
  consistent : Bool := true
  deriving DecidableEq, Repr

def times (b : Mailbox) (m : Move) (t : Moment) := Defence.arrivals b.box [m] t
def At (b : Mailbox) (m : Move) (t d : Moment) :=
  ∃ x ∈ b.box.letters, Mail.Effective b.box.view m t x ∧ x.reached=some d

theorem times_iff (b : Mailbox) (m : Move) (t d : Moment) :
    d ∈ times b m t ↔ At b m t d := by simp [times,Defence.arrivals_iff,At]

def earliest : List Moment → Option Moment
  | [] => none
  | d::ds => match earliest ds with
    | none => some d
    | some k => if d.through k then some d else some k

theorem empty (ds : List Moment) :
    earliest ds=none ↔ ds=[] := by
  cases ds with
  | nil => simp [earliest]
  | cons d ds => cases h : earliest ds <;> simp [earliest,h]; split <;> simp

theorem lowest (ds : List Moment) (d : Moment) (h : earliest ds=some d) :
    d ∈ ds ∧ ∀ e ∈ ds, d.through e=true := by
  induction ds generalizing d with
  | nil => simp [earliest] at h
  | cons p ps ih =>
    cases u : earliest ps with
    | none =>
      have he := (empty ps).mp u
      subst ps
      simp [earliest] at h
      subst d; simp [Moment.through]
    | some q =>
      have hq := ih q u
      rw [earliest,u] at h
      by_cases k : p.through q=true
      · simp [k] at h
        subst d
        refine ⟨List.mem_cons_self ..,?_⟩
        intro e he
        rcases List.mem_cons.mp he with eq | member
        · simp [eq,Moment.through]
        · have hm := hq.2 e member
          simp only [Moment.through_iff] at k hm ⊢
          omega
      · simp [k] at h
        subst d
        refine ⟨List.mem_cons_of_mem _ hq.1,?_⟩
        intro e he
        rcases List.mem_cons.mp he with eq | member
        · subst e
          simp only [Moment.through_iff] at k ⊢
          omega
        · exact hq.2 _ member

theorem first (ds : List Moment) (d : Moment) :
    earliest ds=some d ↔ d ∈ ds ∧ ∀ e ∈ ds, d.through e=true := by
  refine ⟨lowest ds d,?_⟩
  rintro ⟨member,mini⟩
  cases u : earliest ds with
  | none =>
    have h := (empty ds).mp u
    subst ds;cases member
  | some e =>
    obtain ⟨he,g⟩ := lowest ds e u
    have a := g d member
    have b := mini e he
    cases e;cases d
    simp only [Moment.through_iff] at a b
    simp only [Option.some.injEq,Moment.mk.injEq];omega

def boundary (b : Mailbox) (m : Move) (t : Moment) :=
  if !b.consistent then State.conflict
  else if !b.complete then .unknown
  else match earliest (times b m t) with
    | none => .absent
    | some u => .received u

theorem date (b : Mailbox) (m : Move) (t d : Moment) :
    boundary b m t=.received d ↔
      b.consistent=true ∧ b.complete=true ∧ At b m t d ∧ ∀ e, At b m t e → d.through e=true := by
  simp only [←times_iff,← first]
  cases h : b.consistent <;> cases k : b.complete <;> cases w : earliest (times b m t) <;>
    simp [boundary,h,k,w]

theorem absent (b : Mailbox) (m : Move) (t : Moment) :
    boundary b m t=.absent ↔
      b.consistent=true ∧ b.complete=true ∧ ¬ ∃ d, At b m t d := by
  have noneFound : (¬ ∃ d, At b m t d) ↔ earliest (times b m t)=none := by
    simp only [← times_iff,empty]
    cases times b m t with
    | nil => simp
    | cons p ps =>
      have h : ∃ d, d ∈ p::ps := ⟨p,List.mem_cons_self ..⟩
      exact ⟨fun hn => False.elim (hn h), fun he => by cases he⟩
  rw [noneFound]
  cases h : b.consistent <;> cases k : b.complete <;> cases w : earliest (times b m t) <;>
    simp [boundary,h,k,w]
end Dogma.Offset.Cut
