import Dogma.GuaranteeEdition



set_option autoImplicit false
namespace Dogma.Guarantee.Certificate
open Obligations.IndependentGuarantee
deriving instance DecidableEq for Writing, Expiry, Start, Validity, ReservedPower, Document

structure Paper where
  text : Document Key Person
  earliest : Option Nat
  deriving DecidableEq

inductive Source where
  | law | custom | pact (guarantor beneficiary : Person)
  deriving DecidableEq, Repr

def method : Source → Protocol
  | .law => .law
  | .custom => .custom
  | .pact _ _ => .pact

structure Attestation where
  paper : Paper
  author : Person
  rule : Source
  effective : Bool

def valid (d : Paper) (p : Person) (x : Attestation) :=
  x.paper==d && x.author==p && x.effective &&
    match x.rule with
    | .law | .custom => true
    | .pact g b => g==p && d.text.beneficiary==some b

def Fits (d : Paper) (p : Person) (x : Attestation) :=
  x.paper=d ∧ x.author=p ∧ x.effective=true ∧
    ∀ g b, x.rule=.pact g b → g=p ∧ d.text.beneficiary=some b

theorem fits_iff (d p x) : valid d p x=true ↔ Fits d p x := by
  cases h : x.rule <;> simp [valid,Fits,h,and_assoc]

def channel (d : Paper) (p : Person) (xs : List Attestation) : Channel :=
  ⟨d.text.writing.medium,d.text.writing.reliableTerms,d.text.writing.authenticatedIssuer,
   xs.any (valid d p), (xs.filter (valid d p)).map fun x => method x.rule⟩

inductive Outcome where
  | oral | unreadable | noIssuer | unconfirmed | contradictory | incomplete | noMethod | accepted
  deriving DecidableEq, Repr



def examine (d : Paper) (p : Person) (xs : List Attestation) (inventory : Evidence) :=
  if inventory = .conflict then Outcome.contradictory
  else if d.text.writing.medium = .oral then .oral
  else if d.text.writing.reliableTerms=false then .unreadable
  else if d.text.guarantor≠some p then .noIssuer
  else if d.text.writing.authenticatedIssuer≠some p then .unconfirmed
  else if written p (channel d p xs) then .accepted
  else if inventory=.yes then .noMethod else .incomplete

def Verified (d : Paper) (p : Person) (xs : List Attestation) (inventory : Evidence) :=
  inventory≠.conflict ∧ d.text.writing.medium≠.oral ∧ d.text.writing.reliableTerms=true ∧
  d.text.guarantor=some p ∧ d.text.writing.authenticatedIssuer=some p ∧ ∃ x ∈ xs, Fits d p x

theorem channel_iff (d p xs) : written p (channel d p xs)=true ↔
    d.text.writing.medium≠.oral ∧ d.text.writing.reliableTerms=true ∧
    d.text.writing.authenticatedIssuer=some p ∧ ∃ x ∈ xs, Fits d p x := by
  rw [written_iff]
  simp only [channel,List.any_eq_true,fits_iff]
  apply and_congr_right';apply and_congr_right';apply and_congr_right'
  constructor
  · exact And.left
  · rintro ⟨x,g,k⟩
    exact ⟨⟨x,g,k⟩,_,List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨g,(fits_iff ..).mpr k⟩,rfl⟩⟩

theorem verified_iff (d p xs v) : examine d p xs v=.accepted ↔ Verified d p xs v := by
  have t : examine d p xs v=.accepted ↔
      v≠.conflict ∧ d.text.guarantor=some p ∧ written p (channel d p xs)=true := by
    unfold examine
    by_cases a : written p (channel d p xs)=true
    · obtain ⟨m,u,c,_⟩ := (channel_iff ..).mp a
      simp [m,u,c,a]
      split <;> simp_all
    · simp only [a];repeat' first | split | simp_all
  rw [t,channel_iff];unfold Verified
  simp only [and_left_comm,and_comm,and_assoc]

theorem sameEdition {d p v x} (h : examine d p [x] v=.accepted) :
    x.paper=d ∧ x.author=p := by
  obtain ⟨_,_,_,_,_,a,g,b⟩ := (verified_iff ..).mp h
  simp at g;subst a
  exact ⟨b.1,b.2.1⟩

def inspect (d : Paper) (p : Person) (xs : List Attestation) (v : Evidence)
    (c : Case Key Person) (t : Moment) :=
  if examine d p xs v=.accepted then some (Intake.inspect d.text c t) else none

theorem nominal (d p xs v c t n) : inspect d p xs v c t=some (.nominal n) ↔
    Verified d p xs v ∧ ∃ z, d.text.review=.ok (.independent z) ∧
      ∃ w, c.windowAt z (.atMoment ⟨t.day,t.pos⟩)=.ok (some w) ∧
        w.first≤t.day ∧ t.day≤w.last ∧ z.issued≤t.day ∧
        Settlement.Calculates c.observed t.day z.quantity n := by
  rw [←Intake.documented,←verified_iff]
  unfold inspect
  split <;> simp_all
end Dogma.Guarantee.Certificate
