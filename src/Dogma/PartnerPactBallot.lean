import Dogma.CessionConsent
set_option autoImplicit false

namespace Dogma.Cession.Votes.PartnerPact



def Exact (test : Option Bool) (valid pass : Prop) : Prop :=
  (test.isSome = true ↔ valid) ∧ (test = some true ↔ valid ∧ pass)

def Result (valid pass : Prop) : Option Bool → Prop
  | none => ¬ valid
  | some b => valid ∧ (b = true ↔ pass)

theorem Exact.result {test : Option Bool} {valid pass : Prop} (h : Exact test valid pass)
    (out : Option Bool) : test = out ↔ Result valid pass out := by
  obtain ⟨v,p⟩ := h
  cases test with
  | none => cases out <;> simp_all [Result]
  | some x => cases x <;> cases out with
    | none => simp_all [Result]
    | some b => cases b <;> simp_all [Result]


def Assent (m : Move) (sig : List Approval) (p : Person) :=
  ∃ a ∈ sig, a.transfer = m ∧ a.voter = p ∧ a.date.through m.date = true

theorem vote_iff (m : Move) (sig : List Approval) (p : Person) :
    yes m p m.date sig = true ↔ Assent m sig p := yes_iff ..

inductive Reading where
  | byContract
  | separate
  deriving Repr, DecidableEq

def Partners (m : Move) (xs : List Person) :=
  Many.Distinct xs ∧ m.old ∈ xs ∧ 2 ≤ xs.length ∧ m.old ≠ m.next

def Agreement (m : Move) (xs : List Person) (v : Reading) (sig : List Approval) :=
  ∀ p ∈ xs, p ≠ m.old → (v = .separate ∨ p ≠ m.next) → Assent m sig p



def partners (m : Move) (xs : List Person) (v : Reading) (sig : List Approval) :=
  if Many.distinct xs && decide (m.old ∈ xs ∧ 2 ≤ xs.length ∧ m.old ≠ m.next) then
    some ((others m xs).all fun p =>
      (v == .byContract && p == m.next) || yes m p m.date sig)
  else none

theorem partners_exact (m xs v sig) :
    Exact (partners m xs v sig) (Partners m xs) (Agreement m xs v sig) := by
  unfold partners
  split
  · next g =>
    have ok : Partners m xs := by simpa [Partners,Many.distinct_iff] using g
    cases v <;> simp [Exact,ok,Agreement,others,List.mem_filter,List.all_eq_true,vote_iff]
    constructor
    · intro h p hp ho hn
      exact (h p hp ho).resolve_left hn
    · intro h p hp ho
      by_cases eq : p = m.next
      · exact .inl eq
      exact .inr (h p hp ho eq)
  · next g =>
    have bad : ¬ Partners m xs := by simpa [Partners,Many.distinct_iff] using g
    simp [Exact,bad]


theorem readings (m xs sig) (inside : m.next ∈ xs) :
    partners m xs .separate sig = some true ↔
      partners m xs .byContract sig = some true ∧ Assent m sig m.next := by
  rw [(partners_exact ..).2,(partners_exact ..).2]
  constructor
  · rintro ⟨ok,h⟩
    exact ⟨⟨ok,fun p i d _ => h p i d (.inl rfl)⟩,h _ inside (Ne.symm ok.2.2.2) (.inl rfl)⟩
  · rintro ⟨⟨ok,h⟩,n⟩
    refine ⟨ok,fun p i d _ => ?_⟩
    by_cases eq : p = m.next
    · exact eq.symm ▸ n
    exact h p i d (.inr eq)



structure Alternative where
  key : Key
  since : Moment
  effective : Bool
  people : List Person
  deriving Repr, DecidableEq


def Alternative.fixed (a : Alternative) : Pact :=
  ⟨a.key,a.since,a.effective,.only a.people⟩

def Active (m : Move) (a : Alternative) :=
  a.key = m.key ∧ a.effective = true ∧ a.since.through m.date = true

theorem active_iff (m a) : controls m a.fixed = true ↔ Active m a := binding_iff ..

def Creditors (m : Move) (xs : List Person) :=
  Many.Distinct xs ∧ m.old ∈ xs ∧ m.next ∉ xs ∧ 2 ≤ xs.length ∧ m.debtor ∉ xs

def Nominees (m : Move) (xs ps : List Person) :=
  ps ≠ [] ∧ Many.Distinct ps ∧ ∀ p ∈ ps, p ∈ xs ∧ p ≠ m.old

def Valid (m : Move) (xs : List Person) (a : Alternative) :=
  Creditors m xs ∧ (Active m a → Nominees m xs a.people)

def Support (m : Move) (xs : List Person) (a : Alternative) (sig : List Approval) :=
  (Active m a ∧ ∃ p ∈ a.people, Assent m sig p) ∨
  (¬ Active m a ∧ ∀ p ∈ xs, p ≠ m.old → Assent m sig p)

def candidates (m : Move) (xs ps : List Person) :=
  decide (ps ≠ []) && (members m xs (.only ps)).isSome

theorem candidates_iff (m xs ps) : candidates m xs ps = true ↔ Nominees m xs ps := by
  simp only [candidates,members]
  split <;> simp_all [Nominees,Many.distinct_iff,List.all_eq_true]

def alternative (m : Move) (xs : List Person) (a : Alternative) (sig : List Approval) :=
  let live := controls m a.fixed
  if complete m xs && decide (m.debtor ∉ xs) && (!live || candidates m xs a.people) then
    some (if live then a.people.any (fun p => yes m p m.date sig)
          else (others m xs).all (fun p => yes m p m.date sig))
  else none

theorem alternative_exact (m xs a sig) :
    Exact (alternative m xs a sig) (Valid m xs a) (Support m xs a sig) := by
  have cr : (complete m xs && decide (m.debtor ∉ xs)) = true ↔ Creditors m xs := by
    simp [Creditors,group_iff,and_assoc]
  have gate : (complete m xs && decide (m.debtor ∉ xs) &&
      (!controls m a.fixed || candidates m xs a.people)) = true ↔ Valid m xs a := by
    rw [Bool.and_eq_true,cr]
    cases e : controls m a.fixed <;> simp [Valid,← active_iff,e,candidates_iff]
  unfold alternative
  dsimp only
  split
  · next g =>
    have ok := gate.mp g
    cases e : controls m a.fixed <;>
      simp [Exact,ok,Support,← active_iff,e,others,List.all_eq_true,List.mem_filter,
        List.any_eq_true,vote_iff]
  · next g =>
    have bad := mt gate.mpr g
    simp [Exact,bad]

end Dogma.Cession.Votes.PartnerPact
