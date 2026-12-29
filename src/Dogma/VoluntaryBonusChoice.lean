import Dogma.WillDependence
import Dogma.ConditionCases





set_option autoImplicit false
namespace Dogma.Conditions.VoluntaryBonus
open Music

inductive Step where
  | approval
  | instruction
  deriving Repr, DecidableEq



inductive Measure where
  | penalty | interest | damages | suspension | termination | security | other (code : Key)
  deriving Repr, DecidableEq

inductive Trigger where
  | breach
  | refusal
  deriving Repr, DecidableEq

structure Clause where
  number : Key
  measure : Measure
  trigger : Trigger
  deriving Repr, DecidableEq






structure File where
  music : Engagement
  cut : Moment
  facts : Evidence
  outside : Bool
  pass : List Bool
  step : Step
  register : Option (List Key)
  clauses : List Clause
  deriving Repr, DecidableEq

def worlds := [false, true]

theorem exhaustive (x : Bool) : x ∈ worlds := by cases x <;> decide

def event (f : File) (x approval : Bool) :=
  approval && decide (x ∈ f.pass)

def power (f : File) :=
  Influence.classify f.music.bonus f.music.bonus.debtor f.facts worlds (event f)

def Different (f : File) := f.music.bonus.debtor ≠ f.music.bonus.creditor

theorem everyBool (p : Bool → Prop) : (∀ x, p x) ↔ p false ∧ p true :=
  ⟨fun h => ⟨h false,h true⟩, fun h x => by cases x; exact h.1; exact h.2⟩

theorem someBool (p : Bool → Prop) : (∃ x, p x) ↔ p false ∨ p true := by
  constructor
  · rintro ⟨x,h⟩
    cases x
    · exact Or.inl h
    · exact Or.inr h
  · exact fun h => h.elim (fun u => ⟨false,u⟩) (fun u => ⟨true,u⟩)



theorem power_iff (f : File) :
    power f = some (.absolute f.music.bonus.debtor) ↔
    f.facts = .yes ∧ Different f ∧ (∀ x, x ∈ f.pass) := by
  rw [power, Influence.absolute]
  by_cases l : false ∈ f.pass <;> by_cases r : true ∈ f.pass <;>
    simp [Influence.Depends, Influence.Varies, Influence.Also, Different,
      worlds, event, everyBool, someBool, l, r]

theorem mixed_iff (f : File) :
    power f = some (.mixed f.music.bonus.debtor) ↔
    f.facts = .yes ∧ Different f ∧ (∃ x, x ∈ f.pass) ∧ (∃ x, x ∉ f.pass) := by
  rw [power, Influence.relative]
  by_cases l : false ∈ f.pass <;> by_cases r : true ∈ f.pass <;>
    simp [Influence.Depends, Influence.Varies, Influence.Also, Different,
      worlds, event, everyBool, someBool, l, r]

theorem missing_iff (f : File) :
    power f = none ↔ f.facts ≠ .yes ∨ ¬Different f := by
  unfold power Influence.classify
  simp [Different, worlds, List.isEmpty]
  by_cases h : f.facts = .yes <;> simp [h]




def accrues (f : File) (x approval instruct : Bool) :=
  event f x approval && (f.step == .approval || instruct)

theorem accrues_iff (f : File) (x a i : Bool) :
    accrues f x a i = true ↔ a = true ∧ x ∈ f.pass ∧ (f.step = .approval ∨ i = true) := by
  simp [accrues, event, and_assoc]



def LastWord (f : File) :=
  ∀ x a i, accrues f x a i = true ↔ a = true ∧ i = true

theorem lastWord_iff (f : File) :
    LastWord f ↔ (∀ x, x ∈ f.pass) ∧ f.step = .instruction := by
  constructor
  · intro h
    have all (x : Bool) := ((accrues_iff f x true true).mp
      ((h x true true).mpr ⟨rfl,rfl⟩)).2.1
    refine ⟨all, ?_⟩
    cases s : f.step
    · have bad := (h false true false).mp
        ((accrues_iff ..).mpr ⟨rfl,all false,Or.inl s⟩)
      contradiction
    · rfl
  · rintro ⟨all,s⟩ x a i
    simp [accrues_iff,all,s]

def inventory (f : File) :=
  let ns := f.clauses.map Clause.number
  match f.register with
  | none => false
  | some rs => EventKeys.distinct rs && EventKeys.distinct ns &&
      rs.all (fun k => decide (k ∈ ns)) && ns.all (fun k => decide (k ∈ rs))

def Complete (f : File) :=
  ∃ rs, f.register = some rs ∧ EventKeys.Unique rs ∧
    EventKeys.Unique (f.clauses.map Clause.number) ∧
    ∀ k, k ∈ rs ↔ ∃ c ∈ f.clauses, c.number = k

theorem inventory_iff (f : File) : inventory f = true ↔ Complete f := by
  unfold inventory Complete
  cases f.register with
  | none => simp
  | some rs =>
    simp only [Bool.and_eq_true, EventKeys.distinct_iff, List.all_eq_true,
      decide_eq_true_eq, Option.some.injEq, and_assoc]
    simp only [List.mem_map]
    constructor
    · rintro ⟨a,b,u,v⟩
      exact ⟨rs,rfl,a,b,fun k => ⟨u k,v k⟩⟩
    · rintro ⟨_,rfl,a,b,e⟩
      exact ⟨a,b,fun k => (e k).mp,fun k => (e k).mpr⟩

def rest (f : File) :=
  (balance f.music.bonus f.cut f.music.payments).openAmount

def Remaining (f : File) (n : Nat) :=
  0 < n ∧ ∃ p, Received f.music.bonus f.cut f.music.payments p ∧
    p + n = f.music.bonus.units

theorem rest_iff (f : File) (n : Nat) :
    (0 < rest f ∧ rest f = n) ↔ Remaining f n := by
  simp only [rest, balance, settle, Remaining, ← received_iff]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨h,_,rfl,by omega⟩
  · rintro ⟨h,_,rfl,m⟩
    omega




def ready (f : File) :=
  f.facts == .yes && considered f.music f.cut && assessable f.music f.cut &&
    event f f.outside (liked f.music f.cut) && decide (0 < rest f) && inventory f

def History (f : File) (n : Nat) :=
  f.facts = .yes ∧ considered f.music f.cut = true ∧ assessable f.music f.cut = true ∧
  liked f.music f.cut = true ∧ f.outside ∈ f.pass ∧ Remaining f n ∧ Complete f

theorem ready_iff (f : File) (n : Nat) :
    (ready f = true ∧ rest f = n) ↔ History f n := by
  simp only [ready, History, ← rest_iff, event, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, inventory_iff, and_assoc]
  constructor
  · rintro ⟨a,b,c,d,e,g,i,u⟩
    exact ⟨a,b,c,d,e,g,u,i⟩
  · rintro ⟨a,b,c,d,e,g,u,i⟩
    exact ⟨a,b,c,d,e,g,i,u⟩

theorem distinct_parties (f : File) (h : considered f.music f.cut = true) :
    Different f := by
  simp only [considered, proper, Bool.and_eq_true, and_assoc] at h
  exact ((monetary_iff _).mp h.2.1).1

end Dogma.Conditions.VoluntaryBonus
