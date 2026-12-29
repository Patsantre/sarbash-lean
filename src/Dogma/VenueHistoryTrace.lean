import Dogma.VenueHistoryKnowledge



set_option autoImplicit false
namespace Dogma.Venue.History

abbrev Entry := Item Frame

structure Span where
  bond : Bond
  first : Entry
  later : List Entry
  performed : Moment
  deriving Repr, DecidableEq

def Span.entries (s : Span) := s.first :: s.later




def supports (xs ys : List Case) :=
  xs.all fun x => ys.any fun y => x.creditorHomeAtBirth == y.creditorHomeAtBirth

theorem supports_iff (xs ys : List Case) : supports xs ys = true ↔
    ∀ x ∈ xs, ∃ y ∈ ys, x.creditorHomeAtBirth = y.creditorHomeAtBirth := by
  simp [supports, List.all_eq_true, List.any_eq_true]

variable (s : Span)

def valid :=
  Trace.ordered s.entries &&
  s.entries.any (fun e => e.time == s.performed) &&
  s.entries.all fun e =>
    e.deal == s.bond.deal && e.time.through s.performed &&
    Certainty.same s.bond s.first.time e.what.facts &&
    supports s.first.what.facts e.what.facts && supports e.what.facts s.first.what.facts

def Valid : Prop :=
  Trace.Admissible s.entries ∧ (∃ e ∈ s.entries, e.time = s.performed) ∧
  ∀ e ∈ s.entries, e.deal = s.bond.deal ∧ e.time.through s.performed = true ∧
    Certainty.OneDebt s.bond s.first.time e.what.facts ∧
    (∀ x ∈ s.first.what.facts, ∃ y ∈ e.what.facts,
      x.creditorHomeAtBirth = y.creditorHomeAtBirth) ∧
    (∀ y ∈ e.what.facts, ∃ x ∈ s.first.what.facts,
      y.creditorHomeAtBirth = x.creditorHomeAtBirth)

theorem valid_iff : valid s = true ↔ Valid s := by
  simp [valid, Valid, Trace.ordered_iff, Certainty.same_iff, supports_iff,
    List.all_eq_true, List.any_eq_true, and_assoc]

theorem interval (h : Valid s) (e : Entry) (he : e ∈ s.later) :
    s.first.time.earlier e.time = true ∧ e.time.through s.performed = true := by
  have ordered : Trace.Admissible (s.first :: s.later) := h.1
  cases ordered with
  | cons _ _ _ prior =>
    exact ⟨(Moment.before_iff ..).mpr (prior e he).2,
      (h.2.2 e (List.mem_cons_of_mem _ he)).2.1⟩

variable (r : Reading)


def atBirth := both r s.bond s.first.time s.first.time s.first.what

theorem atBirth_iff (a : Nat) : atBirth s r = some a ↔
    s.bond.debtor ≠ s.bond.creditor ∧
    Knows r s.bond s.first.time s.first.time s.first.what.facts s.first.what.debtor a ∧
    Knows r s.bond s.first.time s.first.time s.first.what.facts s.first.what.creditor a :=
  both_iff ..

def address (e : Entry) := resolve r s.bond s.first.time e.what.facts
def AtSite (e : Entry) (a : Nat) := Determines r s.bond s.first.time e.what.facts a

theorem address_iff (e : Entry) (a : Nat) :
    address s r e = some a ↔ AtSite s r e a := resolve_iff ..

theorem knowledge_atBirth (a : Nat) (h : atBirth s r = some a) :
    address s r s.first = some a := both_determines _ _ _ _ _ _ h



def lookup (date : Moment) : Option Entry :=
  if valid s then s.entries.find? (fun e => e.time == date) else none

private theorem find_iff (xs : List Entry) (date : Moment) (e : Entry)
    (ok : Trace.Admissible xs) :
    xs.find? (fun x => x.time == date) = some e ↔ e ∈ xs ∧ e.time = date := by
  induction ok with
  | nil => simp [List.find?]
  | cons x xs _ sep ih =>
    by_cases atDate : x.time = date
    · have hit : (x.time == date) = true := (beq_iff_eq ..).mpr atDate
      simp only [List.find?, hit, Option.some.injEq, List.mem_cons]
      constructor
      · intro eq
        exact ⟨.inl eq.symm, eq ▸ atDate⟩
      · rintro ⟨eq | mem, atE⟩
        · exact eq.symm
        · have less := (sep e mem).2
          rw [atE, atDate] at less
          omega
    · have miss : (x.time == date) = false := by simp [atDate]
      simp only [List.find?, miss, ih, List.mem_cons]
      refine ⟨fun ⟨he,time⟩ => ⟨.inr he,time⟩, ?_⟩
      rintro ⟨rfl | he, time⟩
      · exact False.elim (atDate time)
      · exact ⟨he,time⟩

theorem lookup_iff (date : Moment) (e : Entry) :
    lookup s date = some e ↔ Valid s ∧ e ∈ s.entries ∧ e.time = date := by
  by_cases ok : Valid s
  · simp [lookup, valid_iff, ok, find_iff _ date e ok.1]
  · simp [lookup, valid_iff, ok]

structure Report where
  allCovered : Bool
  site : Option Nat
  debtor : Finding
  creditor : Finding
  jointly : Option Nat
  deriving Repr, DecidableEq

def report (e : Entry) : Report :=
  ⟨covered r s.bond s.first.time e.what.facts, address s r e,
    assess r s.bond s.first.time e.time e.what.facts e.what.debtor,
    assess r s.bond s.first.time e.time e.what.facts e.what.creditor,
    both r s.bond s.first.time e.time e.what⟩

def observe (date : Moment) := (lookup s date).map (report s r)

theorem observe_iff (date : Moment) (out : Report) :
    observe s r date = some out ↔
    Valid s ∧ ∃ e ∈ s.entries, e.time = date ∧ report s r e = out := by
  have mapped : observe s r date = some out ↔
      ∃ e, lookup s date = some e ∧ report s r e = out := by
    unfold observe
    cases lookup s date <;> simp
  simp only [mapped, lookup_iff]
  exact ⟨fun ⟨e,⟨ok,mem,t⟩,res⟩ => ⟨ok,e,mem,t,res⟩,
    fun ⟨ok,e,mem,t,res⟩ => ⟨e,⟨ok,mem,t⟩,res⟩⟩

theorem observe_first (h : Valid s) :
    observe s r s.first.time = some (report s r s.first) ∧
    (report s r s.first).jointly = atBirth s r :=
  ⟨(observe_iff ..).mpr ⟨h,s.first,.head _,rfl,rfl⟩,rfl⟩

private def holds (a : Nat) := s.later.all fun e => address s r e == some a

private def differs (a : Nat) :=
  s.later.any fun e => (address s r e).any (· != a)

def SameAfter (a : Nat) := ∀ e ∈ s.later, AtSite s r e a

def Break (a : Nat) := ∃ e ∈ s.later, ∃ d, AtSite s r e d ∧ d ≠ a

private theorem holds_iff (a : Nat) : holds s r a = true ↔ SameAfter s r a := by
  simp [holds, SameAfter, List.all_eq_true, address_iff]

private theorem differs_iff (a : Nat) : differs s r a = true ↔ Break s r a := by
  have alt (e : Entry) : (address s r e).any (· != a) = true ↔
      ∃ d, AtSite s r e d ∧ d ≠ a := by
    rw [show (∃ d, AtSite s r e d ∧ d ≠ a) ↔
        ∃ d, address s r e = some d ∧ d ≠ a by simp only [address_iff]]
    cases address s r e <;> simp [Option.any]
  simp only [differs, List.any_eq_true, alt, Break]

theorem exclusive (a : Nat) (h : SameAfter s r a) : ¬ Break s r a := by
  rintro ⟨e,he,d,hd,ne⟩
  have eq := (address_iff ..).mpr (h e he)
  rw [(address_iff ..).mpr hd] at eq
  exact ne (Option.some.inj eq)

inductive Outcome where
  | invalid
  | unresolved
  | preserved (initial : Nat)
  | changed (initial : Nat)
  deriving Repr, DecidableEq



def examine : Outcome :=
  if valid s then
    match address s r s.first with
    | none => .unresolved
    | some a =>
      if holds s r a then .preserved a
      else if differs s r a then .changed a
      else .unresolved
  else .invalid

theorem invalid_iff : examine s r = .invalid ↔ ¬ Valid s := by
  rw [← valid_iff]
  simp only [examine]
  cases valid s <;> cases address s r s.first <;> simp
  next u => cases holds s r u <;> cases differs s r u <;> simp

theorem preserved_iff (a : Nat) : examine s r = .preserved a ↔
    Valid s ∧ AtSite s r s.first a ∧ SameAfter s r a := by
  rw [← valid_iff, ← address_iff, ← holds_iff]
  simp only [examine]
  cases valid s <;> cases address s r s.first <;> simp
  next u =>
    cases h : holds s r u <;> cases j : differs s r u <;> simp
    all_goals intro eq; subst u; simp [h]

theorem changed_iff (a : Nat) : examine s r = .changed a ↔
    Valid s ∧ AtSite s r s.first a ∧ Break s r a := by
  rw [← valid_iff, ← address_iff, ← differs_iff]
  simp only [examine]
  cases valid s <;> cases address s r s.first <;> simp
  next u =>
    cases h : holds s r u
    · cases j : differs s r u <;> simp
      all_goals intro eq; subst u; simp [j]
    · simp
      intro eq
      subst u
      rw [← Bool.not_eq_true, differs_iff]
      exact exclusive s r a ((holds_iff ..).mp h)

theorem unresolved_iff_outcome : examine s r = .unresolved ↔
    Valid s ∧ ¬ ∃ a, AtSite s r s.first a ∧ (SameAfter s r a ∨ Break s r a) := by
  have tag : examine s r = .unresolved ↔
      ¬ examine s r = .invalid ∧
        ¬ ∃ a, examine s r = .preserved a ∨ examine s r = .changed a := by
    cases examine s r <;> simp
  rw [tag]
  simp only [invalid_iff, preserved_iff, changed_iff]
  by_cases ok : Valid s
  · simp [ok, ← and_or_left]
  · simp [ok]




theorem relocation_iff (v : Voice) (a : Nat) :
    examine s ⟨v, .all, false⟩ = .changed a ↔
      Valid s ∧ AtSite s ⟨v, .all, false⟩ s.first a ∧
      ∃ e ∈ s.later, ∃ d, AtSite s ⟨v, .all, false⟩ e d ∧
        ∃ x ∈ s.first.what.facts, ∃ y ∈ e.what.facts,
          ∀ who notice, Venue.changed v ⟨x,y,a,d,e.time,who,notice⟩ s.performed = true := by
  rw [changed_iff]
  constructor
  · rintro ⟨ok,base,e,he,d,later,ne⟩
    obtain ⟨prior,cut⟩ := interval s ok e he
    obtain ⟨x,hx⟩ : ∃ x, x ∈ s.first.what.facts := by
      have neFirst := base.1.1
      cases h : s.first.what.facts with
      | nil => exact False.elim (neFirst h)
      | cons x xs => exact ⟨x, .head _⟩
    obtain ⟨y,hy,home⟩ := (ok.2.2 e (List.mem_cons_of_mem _ he)).2.2.2.1 x hx
    obtain ⟨xb,xt⟩ := base.1.2 x hx
    obtain ⟨yb,yt⟩ := later.1.2 y hy
    refine ⟨ok,base,e,he,d,later,x,hx,y,hy,fun who notice => (Venue.changed_iff ..).mpr ?_⟩
    exact ⟨xb.trans yb.symm, xt.trans yt.symm, home, xt.symm ▸ prior, cut, Ne.symm ne,
      (base.2 x hx a).mpr rfl, (later.2 y hy d).mpr rfl,
      fun k => ne ((later.2 y hy a).mp k).symm⟩
  · rintro ⟨ok,base,e,he,d,later,x,_,y,_,all⟩
    have move := (Venue.changed_iff ..).mp (all s.bond.debtor none)
    exact ⟨ok,base,e,he,d,later,Ne.symm move.2.2.2.2.2.1⟩



def tally (reading : Reading) : List Span → Option Nat
  | [] => some 0
  | x :: xs =>
    match examine x reading with
    | .preserved _ => (tally reading xs).map Nat.succ
    | .changed _ => tally reading xs
    | _ => none

def Count (reading : Reading) : List Span → Nat → Prop
  | [], n => n = 0
  | x :: xs, n =>
    ∃ k, Count reading xs k ∧
      (((∃ a, Valid x ∧ AtSite x reading x.first a ∧ SameAfter x reading a) ∧ n = k + 1) ∨
       ((∃ a, Valid x ∧ AtSite x reading x.first a ∧ Break x reading a) ∧ n = k))

theorem tally_iff (xs : List Span) (n : Nat) : tally r xs = some n ↔ Count r xs n := by
  induction xs generalizing n with
  | nil => simp [tally, Count, eq_comm]
  | cons x xs ih =>
    simp only [tally, Count, ← ih, ← preserved_iff, ← changed_iff]
    cases examine x r <;> cases tally r xs <;> simp [eq_comm]

def majority (sample : List Span) : Option Bool :=
  if sample.isEmpty then none
  else (tally r sample).map fun n => decide (sample.length < 2 * n)

theorem majority_iff (sample : List Span) (yes : Bool) :
    majority r sample = some yes ↔ sample ≠ [] ∧
      ∃ n, Count r sample n ∧ (yes = true ↔ sample.length < 2 * n) := by
  have bool (q : Prop) [Decidable q] : decide q = yes ↔ (yes = true ↔ q) := by
    cases yes <;> simp
  simp only [majority, ← tally_iff]
  cases sample with
  | nil => simp [List.isEmpty]
  | cons x xs =>
    cases tally r (x :: xs) <;> simp [List.isEmpty, bool]

end Dogma.Venue.History
