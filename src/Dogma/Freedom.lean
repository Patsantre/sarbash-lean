import Dogma.ShopLiberty



set_option autoImplicit false
namespace Dogma.Freedom

inductive Aspect where | right | sphere
  deriving DecidableEq, Repr

structure Proposal (α : Type) where
  subject : Person
  act : α
  time : Moment
  economic : Bool

structure Limit (α : Type) where
  claimant : Person
  against : Person
  act : α
  first : Moment
  last : Moment
  type : Aspect
  stands : Option Bool
  intrudes : Option Bool

structure Dossier (α : Type) where
  request : Proposal α
  checks : List (Limit α)
  rightsComplete : Bool
  sphereComplete : Bool
  loss : Nat

variable {α : Type} [DecidableEq α]

def relevant (p : Proposal α) (k : Aspect) (x : Limit α) :=
  x.type==k && x.against==p.subject && x.claimant != p.subject &&
  decide (x.act=p.act) && p.time.inside x.first x.last

def Applies (p : Proposal α) (k : Aspect) (x : Limit α) : Prop :=
  x.type=k ∧ x.against=p.subject ∧ x.claimant≠p.subject ∧ x.act=p.act ∧
  x.first.through p.time=true ∧ p.time.through x.last=true

theorem relevant_iff (p : Proposal α) (k x) : relevant p k x=true ↔ Applies p k x := by
  simp [relevant,Applies,Moment.inside,and_assoc]

def harmless (x : Limit α) := x.stands==some false || x.intrudes==some false
def harms (x : Limit α) := x.stands==some true && x.intrudes==some true

def selected (f : Dossier α) (k : Aspect) := f.checks.filter (relevant f.request k)

theorem selected_iff (f : Dossier α) (k x) : x ∈ selected f k ↔
    x∈f.checks ∧ Applies f.request k x := by
  simp [selected,List.mem_filter,relevant_iff]

def complete (f : Dossier α) : Aspect → Bool
 | .right => f.rightsComplete
 | .sphere => f.sphereComplete

def clear (f : Dossier α) (k : Aspect) :=
  complete f k && (selected f k).all harmless
def breach (f : Dossier α) (k : Aspect) := (selected f k).any harms

def Respected (f : Dossier α) (k : Aspect) : Prop :=
  complete f k=true ∧ ∀ x∈f.checks, Applies f.request k x →
    x.stands=some false ∨ x.intrudes=some false

def Invaded (f : Dossier α) (k : Aspect) : Prop :=
  ∃ x∈f.checks, Applies f.request k x ∧ x.stands=some true ∧ x.intrudes=some true

theorem clear_iff (f : Dossier α) (k) : clear f k=true ↔ Respected f k := by
  simp [clear,Respected,List.all_eq_true,selected_iff,harmless]

theorem breach_iff (f : Dossier α) (k) : breach f k=true ↔ Invaded f k := by
  simp [breach,Invaded,List.any_eq_true,selected_iff,harms,and_assoc]

theorem exclusive {f : Dossier α} {k} (h : Respected f k) : ¬ Invaded f k := by
  rintro ⟨x,m,s,a,b⟩
  rcases h.2 x m s with e|e
  · rw [a] at e; cases e
  · rw [b] at e; cases e

def conclusion (f : Dossier α) (k : Aspect) : Option Bool :=
  if breach f k then some false else if clear f k then some true else none

theorem liberty (f : Dossier α) k : conclusion f k=some true ↔ Respected f k := by
  by_cases h : Invaded f k
  · have e : ¬Respected f k := fun a => exclusive a h
    simp [conclusion,breach_iff,h,e]
  · simp [conclusion,breach_iff,h,clear_iff]

theorem obstacle (f : Dossier α) k : conclusion f k=some false ↔ Invaded f k := by
  unfold conclusion
  split <;> simp_all [breach_iff]

theorem unresolved (f : Dossier α) k :
    conclusion f k=none ↔ ¬Respected f k ∧ ¬Invaded f k := by
  rw [←liberty,←obstacle]
  cases conclusion f k with
  | none => simp
  | some r => cases r <;> simp


def economic (f : Dossier α) : Option (Option Bool) :=
  if f.request.economic then some (conclusion f .sphere) else none

theorem economic_iff (f : Dossier α) :
    economic f=some (some true) ↔ f.request.economic=true ∧ Respected f .sphere := by
  cases e : f.request.economic <;> simp [economic,e,liberty]

theorem coincide (f : Dossier α) (e : f.request.economic=true) :
    economic f=some (conclusion f .right) ↔
      (Respected f .right ↔ Respected f .sphere) ∧ (Invaded f .right ↔ Invaded f .sphere) := by
  simp only [economic,e,if_true,Option.some.injEq,←liberty,←obstacle]
  cases conclusion f .right with
  | none =>
    cases conclusion f .sphere with
    | none => simp
    | some b => cases b <;> simp
  | some a =>
    cases conclusion f .sphere with
    | none => cases a <;> simp
    | some b => cases a <;> cases b <;> simp

def both (f : Dossier α) :=
  conclusion f .right==some true && economic f==some (some true)

theorem common (f : Dossier α) :
    both f=true ↔ Respected f .right ∧ f.request.economic=true ∧ Respected f .sphere := by
  simp [both,liberty,economic_iff]

theorem loss_alone (f : Dossier α) (n : Nat) :
    (∀ k, conclusion { f with loss:=n } k=conclusion f k) ∧
    both { f with loss:=n }=both f := ⟨fun _ => rfl,rfl⟩

end Dogma.Freedom
