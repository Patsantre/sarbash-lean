import Dogma.CessionRace
import Obligations.DebtAssumption
set_option autoImplicit false
namespace Dogma.Assumption
open Obligations.DebtAssumption
abbrev Pact := Agreement Key Person
abbrev Record := Facts Key Person

inductive Scope where | originalParties | allThree
  deriving DecidableEq, Repr
inductive Motive where | gift | group | compete | other
  deriving DecidableEq, Repr

def business (s : Scope) (b : Business) :=
  b.creditor && b.original && (s== .originalParties || b.incoming)

def parties (a : Pact) :=
  a.ref.original != a.ref.creditor && a.ref.original != a.ref.incoming && a.ref.creditor != a.ref.incoming



def agrees (v : Scope) (a : Pact) (xs : List Person) (_m : Motive) :=
  parties a && a.participants.all (fun p => decide (p ∈ xs)) &&
    (a.signers != .creditorAndIncoming || business v a.business)

def Valid (s : Scope) (a : Pact) (xs : List Person) : Prop :=
  (a.ref.original ≠ a.ref.creditor ∧ a.ref.original ≠ a.ref.incoming ∧
    a.ref.creditor ≠ a.ref.incoming) ∧ a.ref.incoming ∈ xs ∧
    match a.signers with
    | .debtors => a.ref.original ∈ xs
    | .three => a.ref.original ∈ xs ∧ a.ref.creditor ∈ xs
    | .creditorAndIncoming => a.ref.creditor ∈ xs ∧ a.business.creditor=true ∧
        a.business.original=true ∧ (s=.originalParties ∨ a.business.incoming=true)

theorem signature (v : Scope) (a : Pact) (xs : List Person) (m : Motive) :
    agrees v a xs m = true ↔ Valid v a xs := by
  cases e : a.signers <;>
    simp [agrees,Valid,Agreement.participants,e,parties,business,Bool.and_eq_true,and_assoc,
      and_left_comm,and_comm]

theorem willing (v : Scope) (a : Pact) (xs : List Person) (m : Motive)
    (h : agrees v a xs m = true) : a.ref.incoming ∈ xs :=
  ((signature _ _ _ _).mp h).2.1

theorem indifferent (v : Scope) (a : Pact) (xs : List Person) (m n : Motive) :
    agrees v a xs m = agrees v a xs n := rfl

inductive Instruction where | replacement | delegate | guarantee | acceptance
  deriving DecidableEq, Repr

def oweDelivery (r : Instruction) (d : Bond) (n : Person) :=
  match r with
  | .replacement => [Cession.replace d .debtor n]
  | .acceptance => [d,Cession.replace d .debtor n]
  | .delegate | .guarantee => [d]

theorem distinct (r : Instruction) (d : Bond) (n : Person) (e : n ≠ d.debtor) :
    (∃ x ∈ oweDelivery r d n, x.debtor=n) ↔ r=.replacement ∨ r=.acceptance := by
  cases r <;> simp [oweDelivery,Cession.replace,Ne.symm e]

inductive ReadAs where | literalCreditor | newDebtor
  deriving DecidableEq, Repr

def reading (d : Bond) (n : Person) (v : ReadAs) :=
  Cession.replace d (if v=.newDebtor then .debtor else .creditor) n

theorem correction (d : Bond) (n : Person) (e : n ≠ d.debtor) (v : ReadAs) :
    (reading d n v).debtor=n ↔ v=.newDebtor := by
  cases v <;> simp [reading,Cession.replace,Ne.symm e]

inductive EvidenceOfConsent where
  | unknown | missing | now (received : Moment)
  | inAdvance (byAgreement : Bool) (revoked : Bool) (whenGiven : Moment)

inductive Progress where
  | impossibleDates | notSigned | void | wait | postponed | unknown | changed (date : Moment)
  deriving DecidableEq, Repr

structure Letter where
  ref : Ref Key Person
  sender : Person
  recipient : Person
  sent : Moment
  delivered : Option Moment
  established : Moment

def about (a : Pact) (sign seen : Moment) (l : Letter) :=
  l.ref==a.ref && (l.sender==a.ref.original || l.sender==a.ref.incoming) && l.recipient==a.ref.creditor &&
  sign.through l.sent && l.established.through seen

def arrival (a : Pact) (sign atTime asOf : Moment) (l : Letter) : Option Moment := do
  if !about a sign asOf l then none else
    let d ← l.delivered
    if l.sent.through d && d.through l.established && d.through atTime then some d else none

theorem letter_iff (a : Pact) (sign t s : Moment) (l : Letter) (d : Moment) :
    arrival a sign t s l = some d ↔
    (l.ref=a.ref ∧ (l.sender=a.ref.original ∨ l.sender=a.ref.incoming) ∧ l.recipient=a.ref.creditor ∧
      sign.through l.sent=true ∧ l.established.through s=true) ∧
    l.delivered=some d ∧ l.sent.through d=true ∧ d.through l.established=true ∧ d.through t=true := by
  have g : about a sign s l=true ↔
      (l.ref=a.ref ∧ (l.sender=a.ref.original ∨ l.sender=a.ref.incoming) ∧ l.recipient=a.ref.creditor ∧
      sign.through l.sent=true ∧ l.established.through s=true) := by
    simp [about,Bool.and_eq_true,and_assoc]
  rw [← g]
  cases e : about a sign s l <;> cases q : l.delivered <;>
    simp [arrival,e,q,Bool.and_eq_true,and_assoc] <;>
    (repeat' split) <;> simp_all [and_assoc]
  constructor
  · rintro ⟨w,x,y,rfl⟩; exact ⟨rfl,w,x,y⟩
  · rintro ⟨rfl,w,x,y⟩; exact ⟨w,x,y,rfl⟩

def ready (a : Pact) (t d : Moment) :=
  let date := (a.notBefore.map (fun b => Cession.Prospect.maxTime d ⟨b.day,b.withinDay⟩)).getD d
  if date.through t then Progress.changed date else .postponed



def decideOn (a : Pact) (signed t s : Moment) (consent : EvidenceOfConsent) (l : Letter) :=
  if !t.through s then Progress.impossibleDates else
  if t.earlier signed then Progress.notSigned else
  match consent with
  | .unknown => .unknown
  | .missing => .void
  | .now d => if signed.through d && d.through t then ready a t d else .unknown
  | .inAdvance pact withdrawn given =>
    if !given.earlier signed || (!pact && withdrawn) then .unknown
    else if s.earlier l.established && l.sent.through t then .unknown
    else match arrival a signed t s l with
    | none => .wait
    | some date => ready a t date

theorem dates (a signed t s consent l) :
    decideOn a signed t s consent l=.impossibleDates ↔ t.through s=false := by
  cases k : t.through s
  · simp [decideOn,k]
  cases c : t.earlier signed
  · cases consent <;> simp [decideOn,k,c,ready]
    all_goals repeat' first | split | simp | contradiction
  · simp [decideOn,k,c]

theorem binding (a : Pact) (signed t s given : Moment) (l : Letter) (withdrawn : Bool) :
    decideOn a signed t s (.inAdvance true withdrawn given) l =
      decideOn a signed t s (.inAdvance true false given) l := by cases withdrawn <;> rfl

theorem prior_iff (a : Pact) (signed t s given d : Moment) (l : Letter) (withdrawn : Bool)
    (prior : given.earlier signed=true) (reported : s.earlier l.established=false)
    (rule : a.notBefore=none) :
    decideOn a signed t s (.inAdvance true withdrawn given) l = .changed d ↔
      t.through s=true ∧ t.earlier signed=false ∧ arrival a signed t s l = some d := by
  rw [binding]
  have observed (x : Moment) (h : arrival a signed t s l = some x) :
      x.through t=true := ((letter_iff _ _ _ _ _ _).mp h).2.2.2.2
  cases p : t.through s <;> cases e : t.earlier signed <;> cases h : arrival a signed t s l <;>
    simp [decideOn,prior,reported,p,e,h,ready,rule]
  rename_i x
  simp [observed x h]
end Dogma.Assumption
