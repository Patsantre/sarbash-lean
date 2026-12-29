import Dogma.DraftInterest




set_option autoImplicit false

namespace Dogma.Faith.Negotiations.SignatureUse
open Interest (File Use Entered Invocation Admissible contract advantage)

def mode (strict : Bool) : Reading := {writer with trapRequired := strict}


def acts (f : File) : List (Item ReadingAct) :=
  match f.reading with
  | none => []
  | some y => [y.act]

def signed (f : File) :=
  (Interest.seen f).any (returned f.c f.cut (Interest.seen f) f.offer)

def cited (f : File) :=
  (Interest.seen f).any fun b =>
    returned f.c f.cut (Interest.seen f) f.offer b &&
      (acts f).any (later f.c f.cut b f.clause)


def realized (f : File) :=
  match f.accepted, f.reading with
  | some g, some y => contract f && Interest.invoked f g y
  | _, _ => false

def Signed (f : File) : Prop :=
  ∃ b, returned f.c f.cut (Interest.seen f) f.offer b = true

def Cited (f : File) : Prop :=
  ∃ b y, returned f.c f.cut (Interest.seen f) f.offer b = true ∧
    f.reading = some y ∧ later f.c f.cut b f.clause y.act = true

def Realized (f : File) : Prop :=
  Entered f ∧ ∃ g y, f.accepted = some g ∧ f.reading = some y ∧ Invocation f g y

theorem signed_iff (f : File) : signed f = true ↔ Signed f := by
  simp only [signed, Signed, List.any_eq_true]
  constructor
  · rintro ⟨b, _, w⟩
    exact ⟨b, w⟩
  · rintro ⟨b, w⟩
    have m := w
    simp only [returned, Bool.and_eq_true, decide_eq_true_eq] at m
    exact ⟨b, m.1.1.1, w⟩

theorem cited_iff (f : File) : cited f = true ↔ Cited f := by
  simp only [cited, Cited, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨b, _, w, e, mem, after⟩
    cases eq : f.reading with
    | none => simp [acts, eq] at mem
    | some y =>
      simp [acts, eq] at mem
      exact ⟨b, y, w, rfl, mem ▸ after⟩
  · rintro ⟨b, y, w, eq, after⟩
    have m := w
    simp only [returned, Bool.and_eq_true, decide_eq_true_eq] at m
    exact ⟨b, m.1.1.1, w, y.act, by simp [acts, eq], after⟩

theorem realized_iff (f : File) : realized f = true ↔ Realized f := by
  cases g : f.accepted <;> cases y : f.reading <;>
    simp [realized, Realized, g, y, Interest.contract_iff, Interest.invoked_iff]

theorem entered_signed {f : File} (h : Entered f) : Signed f := by
  obtain ⟨g, b, _, link⟩ := h
  have m := (Interest.link_iff ..).mpr link
  simp only [Interest.link, Bool.and_eq_true] at m
  exact ⟨b, m.1.1.1.1.1⟩

theorem cited_signed {f : File} (h : Cited f) : Signed f := by
  obtain ⟨b, _, w, _⟩ := h
  exact ⟨b, w⟩


theorem realized_cited {f : File} (h : Realized f) : Cited f := by
  obtain ⟨⟨g, b, hg, link⟩, k, y, hk, hy, inv⟩ := h
  have eq : k = g := Option.some.inj (hk.symm.trans hg)
  subst k
  have m := (Interest.link_iff ..).mpr link
  simp only [Interest.link, Bool.and_eq_true] at m
  obtain ⟨_, deal, notice, ver, who, other, after, cut, _⟩ := inv
  refine ⟨b, y, m.1.1.1.1.1, hy, ?_⟩
  simp only [later, Bool.and_eq_true, beq_iff_eq, and_assoc]
  exact ⟨deal, notice, ver, who, other, Moment.trans m.2 after, cut⟩



def Allowed (f : File) (a : Bool) : Prop :=
  (Realized f ∧ ∃ y, f.reading = some y ∧ y.ownAdvantage.allows a = true) ∨
  (¬ Realized f ∧ a = false)

theorem advantage_iff (f : File) (a : Bool) :
    (advantage f).allows a = true ↔ Allowed f a := by
  rw [Allowed, ← realized_iff]
  cases g : f.accepted <;> cases y : f.reading <;>
    simp [realized, advantage, g, y, Evidence.allows]
  rename_i g₀ y₀
  cases contract f <;> cases Interest.invoked f g₀ y₀ <;> simp [Evidence.allows]

structure Outcome where

  gain : Bool
  accepted : Findings

  reproach : Bool
  deriving DecidableEq, Repr

structure Row where
  hidden : Bool
  draft : Findings
  linkedUse : Bool
  outcomes : List Outcome
  deriving DecidableEq, Repr

def draftOf (f : File) (s h : Bool) :=
  judge (mode s) f.c f.clause h (signed f) (cited f)

def outcome (f : File) (s h a : Bool) : Outcome :=
  ⟨a, judge (mode s) f.c f.clause h (contract f) a, Interest.application f s h a⟩

def row (f : File) (s h : Bool) : Row :=
  ⟨h, draftOf f s h, realized f, (advantage f).options.map (outcome f s h)⟩




def evaluate (f : File) (strict : Bool := true) : Option (List Row) :=
  if Interest.usable f then some (f.clause.intention.options.map (row f strict)) else none

def drafts (rows : List Row) := rows.map Row.draft
def accepted (rows : List Row) := rows.bind fun r => r.outcomes.map Outcome.accepted
def reproaches (rows : List Row) := rows.bind fun r => r.outcomes.map Outcome.reproach

theorem draft_projection (f : File) (s : Bool) :
    (evaluate f s).map drafts =
      decideText (mode s) f.c f.cut (Interest.seen f) f.offer f.clause (acts f) := by
  have ord : Trace.ordered (acts f) = true := by
    cases h : f.reading <;> simp [acts, h, Trace.ordered]
  have req (u : Interest.usable f = true) :
      duty f.c (mode s) .forming f.c.left f.c.right .regard = true := by
    have t := ((Interest.usable_iff f).mp u).1
    exact (duty_iff ..).mpr ⟨by simp [t.1], ⟨t.2.1, Or.inl ⟨rfl,rfl⟩⟩,
      Or.inr ⟨Or.inl t.1, Or.inr rfl⟩⟩
  unfold decideText
  change _ = if Interest.usable f && _ && _ then _ else _
  cases h : Interest.usable f with
  | false => simp [evaluate, h]
  | true =>
    simp only [evaluate, h, req h, ord, Bool.and_self, if_true, Option.map, drafts,
      List.map_map]
    rfl

private theorem flatten {α β γ : Type} (xs : List α) (fn : α → β) (g : β → List γ) :
    (xs.map fn).bind g = xs.bind (fun x => g (fn x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change g (fn x) ++ (xs.map fn).bind g = g (fn x) ++ xs.bind _
    rw [ih]

theorem accepted_projection (f : File) (s : Bool) :
    (evaluate f s).map accepted = Interest.alternatives f s := by
  cases h : Interest.usable f <;>
    simp only [evaluate, h, Interest.alternatives, Bool.false_eq_true, if_false, if_true,
      Option.map, accepted, flatten, row, List.map_map] <;> rfl

theorem reproach_projection (f : File) (s : Bool) :
    (evaluate f s).map reproaches = Interest.casesOfUse f s := by
  cases h : Interest.usable f <;>
    simp only [evaluate, h, Interest.casesOfUse, Bool.false_eq_true, if_false, if_true,
      Option.map, reproaches, flatten, row, List.map_map] <;> rfl

end Dogma.Faith.Negotiations.SignatureUse
