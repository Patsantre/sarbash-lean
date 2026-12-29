import Dogma.TenderDeposit
import Dogma.PlaceRules
import Dogma.Recipient




set_option autoImplicit false
namespace Dogma.Deposit

structure Agent where
  paper : Recipient.Mandate
  since : Moment
  endedAt : Option Moment
  deriving Repr, DecidableEq

def current (b : Bond) (t : Moment) (x : Agent) :=
  x.paper.capacity.onDate t == .valid &&
    Recipient.empowered .author {x.paper with capacity:=x.paper.capacity.onDate t} b x.paper.who &&
    x.paper.who != b.creditor && x.since.through t && Recipient.beforeNotice t x.endedAt

def Existing (b : Bond) (t : Moment) (x : Agent) :=
  x.paper.capacity.onDate t = .valid ∧ x.paper.byWhom = b.creditor ∧ x.paper.which = b.key ∧
  x.paper.deal = b.deal ∧ x.paper.who ≠ b.creditor ∧ x.since.through t = true ∧
    ∀ u, x.endedAt = some u → t.earlier u = true

theorem current_iff (b : Bond) (t : Moment) (x : Agent) :
    current b t x = true ↔ Existing b t x := by
  by_cases h : x.paper.capacity.onDate t = .valid <;>
    simp [current,Existing,Recipient.empowered,Recipient.protectedBy,h,Recipient.before_iff,and_assoc]

structure Visit where
  claim : Venue.Case
  moment : Moment
  site : Nat
  present : List Person
  mandates : List Agent
  deriving Repr, DecidableEq

def properlyLocated (v : Visit) :=
  v.claim.born.through v.moment && decide (v.site ∈ Venue.place v.claim)

def Here (v : Visit) :=
  v.claim.born.through v.moment = true ∧ Venue.Legal .quote .all false v.claim v.site

theorem location_iff (v : Visit) : properlyLocated v = true ↔ Here v := by
  simp [properlyLocated,Here,Venue.place,Venue.answers_iff]

def representative (v : Visit) :=
  v.mandates.any (current v.claim.claim v.moment)

def availableAgent (v : Visit) :=
  v.mandates.any fun m =>
    current v.claim.claim v.moment m && decide (m.paper.who ∈ v.present)

def NoOne (v : Visit) :=
  v.claim.claim.creditor ∉ v.present ∧
    ∀ m ∈ v.mandates, Existing v.claim.claim v.moment m → m.paper.who ∉ v.present

def absent (v : Visit) :=
  decide (v.claim.claim.creditor ∉ v.present) && !availableAgent v

theorem absent_iff (v : Visit) : absent v = true ↔ NoOne v := by
  have h : availableAgent v = true ↔
      ∃ m ∈ v.mandates, Existing v.claim.claim v.moment m ∧ m.paper.who ∈ v.present := by
    simp [availableAgent,List.any_eq_true,current_iff]
  have w : (!availableAgent v) = true ↔ ¬availableAgent v = true := by
    cases availableAgent v <;> decide
  simp only [absent,NoOne,Bool.and_eq_true,decide_eq_true_eq,w,h]
  simp

theorem representative_iff (v : Visit) :
    representative v = true ↔ ∃ m ∈ v.mandates, Existing v.claim.claim v.moment m := by
  simp [representative,List.any_eq_true,current_iff]

inductive Kind where | absence | incapacity | dispute | evasion | delay
  deriving Repr, DecidableEq
inductive Unclear where
  | none
  | rivals (p : Person)
  | missingTransfer
  | otherEstablished
  deriving Repr, DecidableEq

structure Facts where
  visit : Visit
  ready : Bool := true
  prevents : List Kind := []
  unable : Bool := false
  issue : Unclear := .none
  evident : Bool := false
  evades : Bool := false
  overdue : Bool := false
  deriving Repr, DecidableEq

def unclear (f : Facts) := f.evident &&
  match f.issue with
  | .none => false
  | .rivals p => p != f.visit.claim.claim.creditor
  | .missingTransfer | .otherEstablished => true

def Apparent (f : Facts) :=
  f.evident = true ∧ (f.issue = .missingTransfer ∨ f.issue = .otherEstablished ∨
    ∃ p, f.issue = .rivals p ∧ p ≠ f.visit.claim.claim.creditor)

theorem apparent_iff (f : Facts) : unclear f = true ↔ Apparent f := by
  unfold unclear Apparent
  cases f.issue <;> simp

def ground (f : Facts) (k : Kind) :=
  f.ready && decide (k ∈ f.prevents) &&
  match k with
  | .absence => properlyLocated f.visit && absent f.visit
  | .incapacity => f.unable && !representative f.visit
  | .dispute => unclear f
  | .evasion => f.evades
  | .delay => f.overdue

def Reason (f : Facts) (k : Kind) :=
  f.ready = true ∧ k ∈ f.prevents ∧
  match k with
  | .absence => Here f.visit ∧ NoOne f.visit
  | .incapacity => f.unable = true ∧ ¬ ∃ m ∈ f.visit.mandates,
      Existing f.visit.claim.claim f.visit.moment m
  | .dispute => Apparent f
  | .evasion => f.evades = true
  | .delay => f.overdue = true

theorem ground_iff (f : Facts) (k : Kind) : ground f k = true ↔ Reason f k := by
  cases k <;> simp [ground,Reason,location_iff,absent_iff,← representative_iff,apparent_iff,and_assoc]

def grounds (f : Facts) := f.prevents.filter (ground f)

theorem grounds_iff (f : Facts) (k : Kind) : k ∈ grounds f ↔ Reason f k := by
  simp only [grounds,List.mem_filter,ground_iff]
  exact ⟨And.right,fun h => ⟨h.2.1,h⟩⟩

end Dogma.Deposit
