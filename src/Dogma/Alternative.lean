import Dogma.Distinct



set_option autoImplicit false
namespace Dogma.Alternative

structure Act where
  mode : Dogma.Mode
  object : Object
  units : Nat
  deriving Repr, DecidableEq

inductive Source where | law | otherAct | contract
  deriving Repr, DecidableEq

inductive To where | creditor | outsider (p : Person)
  deriving Repr, DecidableEq

structure Grant where
  source : Source
  toWhom : To
  deriving Repr, DecidableEq

structure Case where
  debt : Key
  deal : Deal
  d : Person
  k : Person
  fromTime : Moment
  deadline : Moment
  acts : List Act
  grantTo : Option Grant
  basis : Ground := .agreement
  deriving Repr, DecidableEq

def Case.suitable (a : Case) :=
  a.d != a.k && a.fromTime.through a.deadline && decide (1 < a.acts.length) &&
  Many.distinct a.acts && a.acts.all (fun x => decide (0 < x.units)) &&
  match a.grantTo with
  | some ⟨_,.outsider p⟩ => p != a.d && p != a.k
  | _ => true

def Admissible (a : Case) :=
  a.d ≠ a.k ∧ a.fromTime.through a.deadline = true ∧ 1 < a.acts.length ∧
  Many.Distinct a.acts ∧ (∀ x ∈ a.acts, 0 < x.units) ∧
  ∀ s p, a.grantTo = some ⟨s,.outsider p⟩ → p ≠ a.d ∧ p ≠ a.k

theorem suitable_iff (a : Case) : a.suitable = true ↔ Admissible a := by
  unfold Case.suitable Admissible
  cases a.grantTo with
  | none => simp [Many.distinct_iff,List.all_eq_true,and_assoc]
  | some g =>
    obtain ⟨s,t⟩ := g
    cases t <;> simp [Many.distinct_iff,List.all_eq_true,and_assoc]

inductive Reading where | citation | short
  deriving Repr, DecidableEq

def admitted (v : Reading) (s : Source) := v == .citation || s != .otherAct

def holder (v : Reading) (a : Case) :=
  match a.grantTo with
  | none => a.d
  | some ⟨s,t⟩ => if admitted v s then
      match t with | .creditor => a.k | .outsider p => p
    else a.d

def Holder (v : Reading) (a : Case) (p : Person) :=
  (a.grantTo = none ∧ a.d = p) ∨
  (∃ s, a.grantTo = some ⟨s,.creditor⟩ ∧ (v = .citation ∨ s ≠ .otherAct) ∧ a.k = p) ∨
  (∃ s, a.grantTo = some ⟨s,.outsider p⟩ ∧ (v = .citation ∨ s ≠ .otherAct)) ∨
  (v = .short ∧ (∃ t, a.grantTo = some ⟨.otherAct,t⟩) ∧ a.d = p)

theorem holder_iff (v : Reading) (a : Case) (p : Person) : holder v a = p ↔ Holder v a p := by
  unfold holder Holder
  cases a.grantTo with
  | none => simp
  | some g =>
    obtain ⟨s,t⟩ := g
    cases t <;> cases s <;> cases v <;> simp [admitted,and_assoc]

def passes (a : Case) (h : Person) := if h == a.d then a.k else a.d
def beforeChoice (v : Reading) (a : Case) (t : Moment) :=
  if t.through a.deadline then holder v a else passes a (holder v a)

theorem transfer (v : Reading) (a : Case) (t : Moment) (p : Person) :
    beforeChoice v a t = p ↔
      (t.through a.deadline = true ∧ Holder v a p) ∨
      (a.deadline.earlier t = true ∧
        ((Holder v a a.d ∧ a.k = p) ∨ (¬Holder v a a.d ∧ a.d = p))) := by
  have later : a.deadline.earlier t = true ↔ ¬ t.through a.deadline = true := by
    rw [Moment.before_iff,Moment.through_iff]; omega
  simp only [beforeChoice,passes,later,← holder_iff]
  cases t.through a.deadline <;> by_cases h : holder v a = a.d <;> simp [h]

def choice (a : Case) (n : Nat) (xs : List Act) := a.suitable &&
  decide (0 < n) && decide (n < a.acts.length) && xs.length == n &&
  Many.distinct xs && xs.all (fun x => decide (x ∈ a.acts))

def Permitted (a : Case) (n : Nat) (xs : List Act) :=
  Admissible a ∧ 0 < n ∧ n < a.acts.length ∧ xs.length = n ∧ Many.Distinct xs ∧
    ∀ x ∈ xs, x ∈ a.acts

theorem choice_iff (a : Case) (n : Nat) (xs : List Act) :
    choice a n xs = true ↔ Permitted a n xs := by
  simp [choice,Permitted,suitable_iff,Many.distinct_iff,List.all_eq_true,and_assoc]

theorem one (a : Case) (x : Act) :
    choice a 1 [x] = true ↔ Admissible a ∧ x ∈ a.acts := by
  simp [choice,suitable_iff,Many.distinct]
  exact fun _ h => h.2.2.1

theorem not_all (a : Case) (n : Nat) : choice a n a.acts = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_,_,lt,eq,_⟩ := (choice_iff _ _ _).mp h
  omega

def owes (a : Case) (x : Act) := Bond.mk a.debt a.deal a.debt a.basis a.d a.k x.mode x.object x.units

theorem unchanged (a : Case) (x : Act) :
    Owes (owes a x) a.d a.k x.mode x.object x.units := ⟨rfl,rfl,rfl,rfl,rfl⟩

end Dogma.Alternative
