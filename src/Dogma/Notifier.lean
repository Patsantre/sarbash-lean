import Dogma.AssumptionClause






set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.Assumption.Inbox.Notifier
open Obligations.DebtAssumption

structure Power where
  reference : Ref Key Person
  principal : Person
  messenger : Person
  fromDate : Moment
  lastDate : Moment
  deriving DecidableEq

inductive Rule where
  | wording
  | parties
  | authorised (papers : List Power)
  deriving DecidableEq

def party (a : Pact) (p : Person) := p==a.ref.original || p==a.ref.incoming
def Actor (a : Pact) (p : Person) := p=a.ref.original ∨ p=a.ref.incoming

def source (r : Rule) (a : Pact) (l : Letter) :=
  match r with
  | .wording => true
  | .parties => party a l.sender
  | .authorised xs => party a l.sender || xs.any fun p =>
      p.reference==a.ref && party a p.principal && p.messenger==l.sender &&
      l.sent.inside p.fromDate p.lastDate

def From (r : Rule) (a : Pact) (l : Letter) :=
  match r with
  | .wording => True
  | .parties => Actor a l.sender
  | .authorised xs => Actor a l.sender ∨ ∃ p ∈ xs,
      p.reference=a.ref ∧ Actor a p.principal ∧ p.messenger=l.sender ∧
      p.fromDate.through l.sent=true ∧ l.sent.through p.lastDate=true

theorem source_iff (r a l) : source r a l=true ↔ From r a l := by
  cases r <;> simp [From,source,party,Actor,List.any_eq_true,Moment.inside,and_assoc]

def aboutTransfer (r : Rule) (a : Pact) (s t : Moment) (l : Letter) :=
  l.ref==a.ref && source r a l && l.recipient==a.ref.creditor &&
  s.through l.sent && l.sent.through t

def Tells (r : Rule) (a : Pact) (s t : Moment) (l : Letter) :=
  l.ref=a.ref ∧ From r a l ∧ l.recipient=a.ref.creditor ∧
    s.through l.sent=true ∧ l.sent.through t=true

theorem tells_iff (r a s t l) : aboutTransfer r a s t l=true ↔ Tells r a s t l := by
  simp [aboutTransfer,Tells,source_iff,and_assoc]

def delivery (r : Rule) (a : Pact) (s t seen : Moment) (l : Letter) : Option Moment := do
  if !(l.ref==a.ref && source r a l && l.recipient==a.ref.creditor &&
      s.through l.sent && l.established.through seen) then none else
    let d ← l.delivered
    if l.sent.through d && d.through l.established && d.through t then some d else none

def ReceivedBy (r : Rule) (a : Pact) (s t seen : Moment) (xs : List Letter) (d : Moment) :=
  ∃ l ∈ xs, Tells r a s t l ∧ l.established.through seen=true ∧ l.delivered=some d ∧
    l.sent.through d=true ∧ d.through l.established=true ∧ d.through t=true

theorem receipt (r a s t seen l d) :
    delivery r a s t seen l=some d ↔
      Tells r a s t l ∧ l.established.through seen=true ∧ l.delivered=some d ∧
      l.sent.through d=true ∧ d.through l.established=true ∧ d.through t=true := by
  have alt : delivery r a s t seen l=some d ↔
      (l.ref=a.ref ∧ From r a l ∧ l.recipient=a.ref.creditor ∧
      s.through l.sent=true ∧ l.established.through seen=true) ∧ l.delivered=some d ∧
      l.sent.through d=true ∧ d.through l.established=true ∧ d.through t=true := by
    have u : (l.ref==a.ref && source r a l && l.recipient==a.ref.creditor &&
      s.through l.sent && l.established.through seen)=true ↔
        l.ref=a.ref ∧ From r a l ∧ l.recipient=a.ref.creditor ∧
        s.through l.sent=true ∧ l.established.through seen=true := by
      simp [source_iff,and_assoc]
    rw [←u]
    cases v : (l.ref==a.ref && source r a l && l.recipient==a.ref.creditor &&
      s.through l.sent && l.established.through seen) <;> cases q : l.delivered <;>
      simp [delivery,v,q,Bool.and_eq_true,and_assoc] <;>
      (repeat' split) <;> simp_all [and_assoc]
    constructor
    · rintro ⟨w,x,y,rfl⟩; exact ⟨rfl,w,x,y⟩
    · rintro ⟨rfl,w,x,y⟩; exact ⟨w,x,y,rfl⟩
  rw [alt]
  constructor
  · rintro ⟨⟨f,x,y,z,k⟩,e,g,h,n⟩
    have w : l.sent.through t=true := by simp only [Moment.through_iff] at g n ⊢; omega
    exact ⟨⟨f,x,y,z,w⟩,k,e,g,h,n⟩
  · rintro ⟨⟨f,x,y,z,_⟩,k,e,g,h,n⟩
    exact ⟨⟨f,x,y,z,k⟩,e,g,h,n⟩

def gathered (r a s t seen) (xs : List Letter) := xs.filterMap (delivery r a s t seen)

theorem gather_iff (r a s t seen xs d) :
    d ∈ gathered r a s t seen xs ↔ ReceivedBy r a s t seen xs d := by
  have m : d ∈ gathered r a s t seen xs ↔ ∃ l ∈ xs, delivery r a s t seen l=some d := by
    induction xs with
    | nil => simp [gathered,List.filterMap]
    | cons l xs ih =>
      cases h : delivery r a s t seen l <;>
        simp [gathered,h,List.filterMap] at ih ⊢ <;> simp [ih,eq_comm]
  simp only [m,ReceivedBy,receipt]
end Dogma.Assumption.Inbox.Notifier
