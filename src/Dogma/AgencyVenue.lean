import Dogma.AgencyEarly
set_option autoImplicit false
namespace Dogma.Agency.Advance
open Early Early.Tender




def install (x : File) :=
  if x.terms.places=[] then
    {x with terms:={x.terms with places:=[⟨.ordinary,x.whereAt⟩]}}
  else x

def placed (w k p c) (x : File) :=
  if (c : Venue.Case).claim==x.context.claim && decide (x.whereAt∈Venue.answers w k p c) &&
      (x.terms.places.isEmpty || Standard.response .alternative x.terms.places x.whereAt == .yes)
  then some (install x) else none

theorem agrees (w k p c x y) : placed w k p c x=some y ↔
    c.claim=x.context.claim ∧ Venue.Legal w k p c x.whereAt ∧
    (x.terms.places=[] ∨ Standard.Allowed .alternative x.terms.places x.whereAt) ∧
    y=install x := by
  have a : x.terms.places.isEmpty=true ↔ x.terms.places=[] := by
    cases x.terms.places <;> simp [List.isEmpty]
  have choose (z : Bool) : (if z then some (install x) else none)=some y ↔
      z=true ∧ y=install x := by cases z <;> simp [eq_comm]
  unfold placed
  rw [choose]
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq,a,
    Venue.answers_iff,Standard.correct_iff,and_assoc]

theorem atPoint (w k p c x y) (h : placed w k p c x=some y) :
    Standard.Allowed .alternative y.terms.places y.whereAt ∧ y.prior=x.prior ∧
    y.proposed=x.proposed ∧ y.context=x.context := by
  obtain ⟨_,_,u,rfl⟩ := (agrees ..).mp h
  unfold install
  split
  · change Standard.Allowed .alternative [⟨.ordinary,x.whereAt⟩] x.whereAt ∧ _
    refine ⟨(Standard.possible_iff ..).mp ?_,rfl,rfl,rfl⟩
    simp [Standard.possibilities,Standard.cumulative,Standard.program,Standard.Source.primary]
  · next a => exact ⟨u.resolve_left a,rfl,rfl,rfl⟩

def atVenue (w k p c x v f d e space harmless) :=
  (placed w k p c x).bind fun y => hear v f y d e space harmless

theorem received (w k p c x v f d e space harmless n flag)
    (h : atVenue w k p c x v f d e space harmless=some (n,flag)) :
    Venue.Legal w k p c x.whereAt ∧ e.what.proposal=x.proposed ∧
    n+(if e.what.choice=.accepted then x.proposed.what.units else 0)=
      x.context.claim.units-History.total x.proposed.time x.prior := by
  obtain ⟨y,u,r⟩ := (Option.bind_eq_some ..).mp h
  obtain ⟨_,g,z,b⟩ := atPoint _ _ _ _ _ _ u
  obtain ⟨_,_,i,a,_⟩ := (outcome ..).mp r
  simp only [linked,Bool.and_eq_true,beq_iff_eq,and_assoc] at i
  exact ⟨((agrees ..).mp u).2.1,i.2.2.2.2.1.trans z,by simpa [g,z,b] using a⟩
end Dogma.Agency.Advance
