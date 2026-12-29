import Dogma.VaryingSides





set_option autoImplicit false
namespace Dogma.Plural.Formation.Originating

inductive Feature where
  | acted | caused | owner | received | atExpense | employer | onDuty | happened
  | specified (n : Key)
  deriving DecidableEq, Repr

structure Episode where
  number : Key
  asset : Key
  deriving DecidableEq, Repr

structure Fact where
  event : Episode
  who : Person
  mark : Feature
  deriving DecidableEq, Repr

structure Statute where
  trigger : List Feature
  charged : List Feature
  holder : List Feature
  deriving DecidableEq, Repr

structure EvidenceFile where
  event : Episode
  people : List Person
  record : List Fact
  complete : Evidence
  willing : List Person

def has (f : EvidenceFile) (p : Person) (m : Feature) :=
  decide (Fact.mk f.event p m ∈ f.record)

def happens (f : EvidenceFile) (l : Statute) :=
  l.trigger.all fun m => f.people.any fun p => has f p m

def role (f : EvidenceFile) (need : List Feature) (p : Person) :=
  need.all (has f p)

def admissible (f : EvidenceFile) (l : Statute) :=
  f.complete == Evidence.yes && !l.charged.isEmpty && !l.holder.isEmpty &&
    Many.distinct f.people &&
    f.record.all (fun a => a.event != f.event || decide (a.who ∈ f.people))

def Proper (f : EvidenceFile) (l : Statute) :=
  f.complete = .yes ∧ l.charged ≠ [] ∧ l.holder ≠ [] ∧
    Many.Distinct f.people ∧ ∀ a ∈ f.record, a.event = f.event → a.who ∈ f.people

def Has (f : EvidenceFile) (p : Person) (m : Feature) :=
  Fact.mk f.event p m ∈ f.record

def Circumstance (f : EvidenceFile) (l : Statute) :=
  ∀ m ∈ l.trigger, ∃ p ∈ f.people, Has f p m

def Selects (f : EvidenceFile) (l : Statute) (d k : Person) :=
  Circumstance f l ∧ d ∈ f.people ∧ k ∈ f.people ∧ d ≠ k ∧
  (∀ m ∈ l.charged, Has f d m) ∧ (∀ m ∈ l.holder, Has f k m)

def route (f : EvidenceFile) (l : Statute) (d k : Person) :=
  happens f l && decide (d ∈ f.people) && decide (k ∈ f.people) && d != k &&
    role f l.charged d && role f l.holder k

theorem proper_iff (f l) : admissible f l = true ↔ Proper f l := by
  have ne (xs : List Feature) : (!xs.isEmpty) = true ↔ xs ≠ [] := by
    cases xs <;> simp [List.isEmpty]
  have alive (a : Fact) : (a.event != f.event || decide (a.who ∈ f.people)) = true ↔
      (a.event = f.event → a.who ∈ f.people) := by
    by_cases e : a.event = f.event <;> simp [e]
  simp only [admissible,Proper,Bool.and_eq_true,beq_iff_eq,ne,Many.distinct_iff,
    List.all_eq_true,alive,and_assoc]

theorem route_iff (f l d k) : route f l d k = true ↔ Selects f l d k := by
  simp only [route,Selects,role,happens,Circumstance,Has,has,Bool.and_eq_true,
    List.all_eq_true,List.any_eq_true,decide_eq_true_eq,bne_iff_ne,and_assoc]

abbrev Endpoints := Person × Person

def enumerate (f : EvidenceFile) (l : Statute) :=
  f.people.bind fun d => Joint.run f.people (route f l d) (fun k => (d,k))

def parties (f : EvidenceFile) (l : Statute) : Option (List Endpoints) :=
  if admissible f l then some (enumerate f l) else none

theorem entries (f l d k) : (d,k) ∈ enumerate f l ↔ Selects f l d k := by
  rw [enumerate,Joint.collect]
  constructor
  · rintro ⟨u,_,p⟩
    obtain ⟨v,_,h,e⟩ := (Joint.run_iff _ _ _ _ _ (route_iff f l u)).mp p
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact h
  · intro h
    exact ⟨d,h.2.1,(Joint.run_iff _ _ _ _ _ (route_iff f l d)).mpr ⟨k,h.2.2.1,h,rfl⟩⟩

theorem parties_iff (f l d k) :
    (∃ pairs, parties f l = some pairs ∧ (d,k) ∈ pairs) ↔ Proper f l ∧ Selects f l d k := by
  cases h : admissible f l <;> simp [parties,h,← proper_iff] <;> exact entries ..

theorem noChoice (f l wishes) : parties {f with willing:=wishes} l = parties f l := rfl

theorem exclusive {f l d k} (v : Selects f l d k) {m} (n : m ∈ l.charged)
    {g : EvidenceFile} (lack : ¬ Has g d m) :
    d ∈ f.people ∧ ¬ Selects g l d k :=
  ⟨v.2.1,fun s => lack (s.2.2.2.2.1 m n)⟩

end Dogma.Plural.Formation.Originating
