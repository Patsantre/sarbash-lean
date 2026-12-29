import Dogma.GuaranteeAllKinds
import Dogma.GuaranteeChange


set_option autoImplicit false
namespace Dogma.Guarantee.Revision.Reserved
open Obligations.IndependentGuarantee (ReservedPower PowerScope VariationForm AssignedSetoff
  AssignmentClause LiabilityLimit)
abbrev Carrier := Obligations.IndependentGuarantee.Medium
abbrev Rule := ReservedPower Key
inductive Edit where
  | cancel | set (n : Nat) | expiry (day : Nat) | event (id : Key)
  | required (keys : List Key) | setoff (terms : AssignedSetoff Key)
  | assignment (clause : AssignmentClause) | liability (limit : LiabilityLimit)
  deriving DecidableEq

def covers (n : Nat) (s : PowerScope) (a : Edit) :=
  match s,a with
  | .revoke,.cancel | .changeAmount,.set _ | .changeExpiry,.expiry _
  | .changeCallEvent,.event _ | .changeRequiredFacts,.required _
  | .changeSetoff,.setoff _ | .changeAssignment,.assignment _
  | .changeLiabilityLimit,.liability _ => true
  | .reduceFixed,.set m => decide (m<n)
  | .fixedUpTo cap,.set m => decide (m≤cap)
  | _,_ => false

structure Initiative where
  edition : Certificate.Paper
  key : Key
  issuer : Person
  addressee : Person
  change : Edit
  arrived : Moment
  medium : Carrier
  channel : Option Key
  deriving DecidableEq
inductive FormReading where | writing | sameMedium deriving DecidableEq

def shape (v : FormReading) (x : Initiative) (r : Rule) :=
  match r.form with
  | some .oral => x.medium==Obligations.IndependentGuarantee.Medium.oral
  | some .written => x.medium != .oral
  | some (.specified k c) => x.medium==k && x.channel==some c
  | none => if v=FormReading.writing then x.medium != .oral else x.medium==x.edition.text.writing.medium

theorem ordinary (x : Initiative) (r : Rule) (h : r.form=none) :
    (shape .writing x r=true ↔ x.medium≠.oral) ∧
    (shape .sameMedium x r=true ↔ x.medium=x.edition.text.writing.medium) := by
  simp [shape,h]
structure Answer where
  on : Initiative
  accepts : Bool
  letter : Consent

def valid (p : Initiative) (t : Moment) (a : Answer) :=
  a.on==p && a.accepts && a.letter.proposal==p.key &&
  a.letter.signer==p.addressee && a.letter.to==p.issuer &&
  p.arrived.earlier a.letter.sent && a.letter.sent.through a.letter.received &&
  a.letter.received.through t

theorem received (p t a) : valid p t a=true ↔
    a.on=p ∧ a.accepts=true ∧ a.letter.proposal=p.key ∧
    a.letter.signer=p.addressee ∧ a.letter.to=p.issuer ∧
    p.arrived.earlier a.letter.sent=true ∧ a.letter.sent.through a.letter.received=true ∧
    a.letter.received.through t=true := by simp [valid,and_assoc]

def works (v : FormReading) (p : Initiative) (n : Nat) (events : List Key)
    (answers : List Answer) (t : Moment) (r : Rule) :=
  covers n r.scope p.change && shape v p r &&
  r.condition.all (fun k => decide (k ∈ events)) &&
  (!r.withAssent || answers.any (valid p t))

def granted (v : FormReading) (p : Initiative) (n events answers t) :=
  p.arrived.through t && p.edition.text.reservedPowers.any (works v p n events answers t)

theorem oneRule (v p n es cs t) : granted v p n es cs t=true ↔
    p.arrived.through t=true ∧ ∃ r ∈ p.edition.text.reservedPowers,
      covers n r.scope p.change=true ∧ shape v p r=true ∧
      (∀ k, r.condition=some k → k∈es) ∧
      (r.withAssent=false ∨ ∃ a ∈ cs, valid p t a=true) := by
  simp only [granted,works,Bool.and_eq_true,List.any_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',and_assoc]
  have u (r : Rule) : r.condition.all (fun k => decide (k∈es))=true ↔
      ∀ k, r.condition=some k → k∈es := by cases r.condition <;> simp
  simp only [u]

theorem noPower (v : FormReading) (p : Initiative) (n es cs t) (h : p.edition.text.reservedPowers=[]) :
    granted v p n es cs t=false := by simp [granted,h]

theorem needed (v : FormReading) (p : Initiative) (n es cs t)
    (all : ∀ r ∈ p.edition.text.reservedPowers, covers n r.scope p.change=true → r.withAssent=true)
    (ok : granted v p n es cs t=true) :
    ∃ a ∈ cs, a.on=p ∧ a.accepts=true ∧ a.letter.proposal=p.key ∧
      a.letter.signer=p.addressee ∧ a.letter.to=p.issuer ∧
      p.arrived.earlier a.letter.sent=true ∧ a.letter.sent.through a.letter.received=true ∧
      a.letter.received.through t=true := by
  obtain ⟨_,r,k,l,_,_,a⟩ := (oneRule ..).mp ok
  obtain ⟨b,m,u⟩ := a.resolve_left (by simp [all r k l])
  exact ⟨b,m,(received ..).mp u⟩
end Dogma.Guarantee.Revision.Reserved
