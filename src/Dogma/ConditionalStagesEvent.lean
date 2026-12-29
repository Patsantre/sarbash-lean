import Dogma.ConditionalStages
import Dogma.Redress




set_option autoImplicit false
namespace Dogma.Conditions.Stages



inductive Fact where
  | recorded (what : Incident)
  | act (actor : Person) (kind : Key)
  | fall (key : Key)
  deriving Repr, DecidableEq

def record (e : Item Incident) : Item Fact := ⟨e.uid,e.deal,e.time,.recorded e.what⟩

structure History where
  events : List (Item Fact)
  breaches : List Redress.Incident


  archive : Deal → Moment → Moment → Evidence

def wanted : Trigger → Bool
  | .invoice b | .ballot _ _ b | .action _ _ b => b
  | .other _ | .callOnLoss _ => true

def content (a : Clause) : Fact :=
  match a.cause with
  | .invoice _ => .recorded (.invoice a.debt.creditor a.debt.debtor a.debt.key)
  | .ballot p k _ => .recorded (.vote p k)
  | .action p k _ => .act p k
  | .other k => .recorded (.external k)
  | .callOnLoss k => .fall k

def inStage (a : Clause) (h : History) (t : Moment) :=
  a.stage == .regular || h.breaches.any fun i =>
    i.debt == a.debt && i.kind != .none && i.event.inside a.signed t

def InStage (a : Clause) (h : History) (t : Moment) : Prop :=
  a.stage = .regular ∨ ∃ i ∈ h.breaches, i.debt = a.debt ∧ i.kind ≠ .none ∧
    a.signed.through i.event = true ∧ i.event.through t = true

theorem stage_iff (a h t) : inStage a h t = true ↔ InStage a h t := by
  simp [inStage, InStage, List.any_eq_true, Moment.inside, and_assoc]

def ready (a : Clause) (h : History) (t : Moment) :=
  t.inside a.signed a.last && (wanted a.cause || t == a.last) &&
    Trace.ordered (through h.events t) && inStage a h t

def Ready (a : Clause) (h : History) (t : Moment) : Prop :=
  a.signed.through t = true ∧ t.through a.last = true ∧
  (wanted a.cause = true ∨ t = a.last) ∧
  Trace.Admissible (through h.events t) ∧ InStage a h t

theorem ready_iff (a h t) : ready a h t = true ↔ Ready a h t := by
  simp [ready, Ready, Moment.inside, Trace.ordered_iff, stage_iff, and_assoc]



def seen (a : Clause) (h : History) (t : Moment) :=
  h.events.any fun e => e.deal == a.debt.deal && e.what == content a &&
    e.time.inside a.signed t && (!wanted a.cause || e.time == t)

def Seen (a : Clause) (h : History) (t : Moment) : Prop :=
  ∃ e ∈ h.events, e.deal = a.debt.deal ∧ e.what = content a ∧
    a.signed.through e.time = true ∧ e.time.through t = true ∧
    (wanted a.cause = true → e.time = t)

theorem seen_iff (a h t) : seen a h t = true ↔ Seen a h t := by
  cases w : wanted a.cause <;> simp [seen, Seen, w, List.any_eq_true, Moment.inside, and_assoc]

def completeness (a : Clause) (h : History) (t : Moment) :=
  h.archive a.debt.deal a.signed t

def test (recorded : Bool) (full : Evidence) (sign : Bool) :=
  Evidence.conclude (Window.found recorded full).options (fun b => b == sign)

theorem test_iff (recorded full sign) : test recorded full sign = .yes ↔
    full ≠ .conflict ∧ ((sign = true ∧ recorded = true) ∨
      (sign = false ∧ full = .yes ∧ recorded ≠ true)) := by
  cases recorded <;> cases full <;> cases sign <;> decide

def occasion (a : Clause) (h : History) (t : Moment) : Option Evidence :=
  if ready a h t then some (test (seen a h t) (completeness a h t) (wanted a.cause))
  else none

def Realized (a : Clause) (h : History) (t : Moment) :=
  Ready a h t ∧ completeness a h t ≠ .conflict ∧
    ((wanted a.cause = true ∧ Seen a h t) ∨
     (wanted a.cause = false ∧ completeness a h t = .yes ∧ ¬ Seen a h t))

theorem realization (a h t) : occasion a h t = some .yes ↔ Realized a h t := by
  cases w : ready a h t <;>
    simp [occasion, Realized, ← ready_iff, w, test_iff, seen_iff]


theorem possible (a h t b) :
    (∃ answer, occasion a h t = some answer ∧ answer.allows b = true) ↔
      Ready a h t ∧ ∃ event : Bool,
        (completeness a h t ≠ .conflict ∧ (Seen a h t → event = true) ∧
          (completeness a h t = .yes → (event = true ↔ Seen a h t))) ∧
        ((event == wanted a.cause) = b) := by
  have eq (x y : Bool) : x = y ↔ (x = true ↔ y = true) := by cases x <;> cases y <;> decide
  cases w : ready a h t <;>
    simp only [occasion, ← ready_iff, w, test, Bool.false_eq_true, if_true, if_false]
  · simp
  · simp only [Option.some.injEq, exists_eq_left', Evidence.conclude_iff, Evidence.option_iff,
      Window.possible, true_and]
    apply exists_congr
    intro event
    rw [eq event (seen a h t), seen_iff]



inductive Timing where | both | signingOnly
  deriving Repr, DecidableEq

structure Report where
  agreement : Decision
  currentBar : Evidence
  occurrence : Option Evidence
  deriving Repr, DecidableEq

def evaluate (v : Source) (f : File) (h : History) (t : Moment) : Report :=
  ⟨agree v f, restriction f t, occasion f.text h t⟩

def Report.invoke (r : Report) (p : Timing) : Option Source :=
  if (p == .signingOnly || r.currentBar == .no) && r.occurrence == some .yes then
    match r.agreement with
    | .admitted s => some s
    | _ => none
  else none

theorem invoke_iff (r : Report) (p s) : r.invoke p = some s ↔
    r.agreement = .admitted s ∧ (p = .signingOnly ∨ r.currentBar = .no) ∧
    r.occurrence = some .yes := by
  unfold Report.invoke
  split
  · next g =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at g
    cases r.agreement <;> simp [g.1, g.2]
  · next g =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at g
    exact iff_of_false (by simp) (fun z => g z.2)

theorem stages (v f h t p s) :
    (evaluate v f h t).invoke p = some s ↔
    Admission v f s ∧ (p = .signingOnly ∨ Clear f t) ∧ Realized f.text h t := by
  simp only [invoke_iff, evaluate, agreement, absent, realization]

theorem both (v f h t s) :
    (evaluate v f h t).invoke .both = some s ↔
    Agreed f ∧ Cited v f.text.change s ∧ Clear f f.text.signed ∧
      Clear f t ∧ Realized f.text h t := by
  simp [stages, Admission, and_assoc]


theorem unavailable (v f h t p) :
    (evaluate v f h t).invoke p = none ↔
      ¬ ∃ s, Admission v f s ∧ (p = .signingOnly ∨ Clear f t) ∧ Realized f.text h t := by
  simp only [← stages]
  cases (evaluate v f h t).invoke p <;> simp

theorem common (f : File) (h t) (listed : Listed f.text.change) :
    evaluate .quotation f h t = evaluate .commentary f h t := by
  have direct (v) : cite v f.text.change = some .quotation :=
    (citation ..).mpr (.inl ⟨rfl,listed⟩)
  simp only [evaluate, agree, direct]

theorem noCure (v f h t p) (bad : ∃ b, Blocks f f.text.signed b) :
    (evaluate v f h t).invoke p = none := by
  cases e : (evaluate v f h t).invoke p with
  | none => rfl
  | some s =>
    have a := (absent ..).mpr ((stages ..).mp e).1.2.2
    rw [(present ..).mpr bad] at a
    contradiction

theorem difference (v f h t s) :
    ((evaluate v f h t).invoke .signingOnly = some s ∧
      (evaluate v f h t).invoke .both = none) ↔
    Admission v f s ∧ Realized f.text h t ∧ ¬ Clear f t := by
  rw [stages]
  simp only [true_or, true_and]
  constructor
  · rintro ⟨⟨a,r⟩,n⟩
    refine ⟨a,r,fun c => ?_⟩
    rw [(stages ..).mpr ⟨a,.inr c,r⟩] at n
    contradiction
  · rintro ⟨a,r,c⟩
    refine ⟨⟨a,r⟩,?_⟩
    cases e : (evaluate v f h t).invoke .both with
    | none => rfl
    | some u => exact (c (((stages ..).mp e).2.1.resolve_left (by decide))).elim


theorem creation (f h t) (newRight : f.text.change = .create)
    (ag : Agreed f) (early : Clear f f.text.signed) (now : Clear f t)
    (event : Realized f.text h t) :
    agree .quotation f = .silent ∧
    (evaluate .quotation f h t).invoke .both = none ∧
    (evaluate .commentary f h t).invoke .both = some .commentary := by
  have no : ¬ ∃ b, Blocks f f.text.signed b := by
    rw [← present, (absent ..).mpr early]
    decide
  have gap := (omitted .quotation f).mpr ⟨ag,no,rfl,.inl newRight⟩
  refine ⟨gap,?_,(both ..).mpr ⟨ag,.inr ⟨rfl,rfl,.inl newRight⟩,early,now,event⟩⟩
  simp [Report.invoke, evaluate, gap]

end Dogma.Conditions.Stages
