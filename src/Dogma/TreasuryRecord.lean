import Dogma.TreasuryResidual




set_option autoImplicit false
namespace Dogma.Edict.Treasury.Record
open Revival (Cause Removal)

structure Petition where
  act : Order
  applicant : Person
  court : Key
  filed : Moment
  deriving DecidableEq, Repr
structure Decision where
  act : Order
  authority : Key
  lifting : Removal
  known : Moment
  confirmed : Evidence
  deriving DecidableEq, Repr


def separateCourt (g : Order) (k : Person) :=
  k != g.fromWho.organ && k != g.fromWho.treasury && k != g.target.debtor && k != g.target.creditor

def addresses (a : Claim) (d : Decision) (p : Petition) :=
  (orderOf a).challenged && p.act==orderOf a && p.applicant==a.claimant &&
    p.court==d.authority && chapter a p.filed && p.filed.earlier d.lifting.since && separateCourt p.act p.court

def documents (a : Claim) (d : Decision) (m : Option Petition) (t : Moment) :=
  d.confirmed==Evidence.yes && d.act==orderOf a && d.lifting==endOf a &&
  d.lifting.since.through d.known && d.known.through t &&
  Revival.lifted d.act d.lifting t &&
  match d.lifting.result with
  | .invalidity => m.any (addresses a d)
  | .repeal => true

theorem lawsuit (a d m t) (h : documents a d m t=true) (i : (endOf a).result=.invalidity) :
    d.act=orderOf a ∧ d.lifting=endOf a ∧ d.known.through t=true ∧
    ∃ p, m=some p ∧ p.act=d.act ∧ p.court=d.authority ∧ p.applicant=a.claimant ∧
    chapter a p.filed=true ∧ p.filed.earlier d.lifting.since=true ∧ separateCourt d.act p.court=true := by
  simp only [documents,Bool.and_eq_true,beq_iff_eq,and_assoc] at h
  obtain ⟨_,w,l,_,u,_,k⟩ := h
  refine ⟨w,l,u,?_⟩
  rw [←l] at i
  cases m <;> simp [i,Option.any,addresses,w,and_assoc] at k ⊢
  exact ⟨k.2.1,k.2.2.2.1,k.2.2.1,by rw [← k.2.1];exact k.2.2.2.2⟩

def named (a : Claim) := Redress.newDuty (event a) a.cost

def cash (a : Claim) (t : Moment) (xs : List (Item Delivery)) :=
  let es := payments a t xs
  if Trace.ordered es && separate a t xs then
    some (volume (named a) t (es.filter fun e => a.cost.atTime.through e.time))
  else none

theorem paid (v a t u y xs n) (h : due v a t u y xs=some n) :
    ∃ j, cash a t xs=some j ∧ n=a.cost.units-j := by
  obtain ⟨b,g,c,e,k,f,p⟩ := (balance ..).mp h
  obtain ⟨_,_,_,_,_,rfl⟩ := (ground ..).mp g
  exact ⟨k,by simp [cash,(Trace.ordered_iff ..).mpr c,e,named,(received_iff ..).mpr f],p.symm⟩

def branches (v : Reading) (a : Claim) (t : Moment) (u y : Evidence)
    (xs : List (Item Delivery)) :=
  u.options.bind fun b => y.options.map fun c => (b,c,due v a t b c xs)

def examine (v : Reading) (a : Claim) (d : Decision) (m : Option Petition) (t : Moment)
    (u y : Evidence) (xs : List (Item Delivery)) :=
  (chapter a t,cash a t xs,
    if documents a d m t then some (branches v a t u y xs) else none)

theorem alternatives (v a d m t u y xs b c n) :
    (∃ z, (examine v a d m t u y xs).2.2=some z ∧ (b,c,n) ∈ z) ↔
      documents a d m t=true ∧ u.allows b=true ∧ y.allows c=true ∧ due v a t b c xs=n := by
  cases k : documents a d m t <;>
    simp [examine,k,branches,Joint.collect,List.mem_map,Evidence.option_iff,and_assoc]
  constructor
  · rintro ⟨_,p,_,w,rfl,rfl,z⟩
    exact ⟨p,w,z⟩
  rintro ⟨p,w,z⟩
  exact ⟨b,p,c,w,rfl,rfl,z⟩

theorem verified (v a d m t u y xs b c n)
    (h : ∃ z, (examine v a d m t u y xs).2.2=some z ∧ (b,c,some n) ∈ z) :
    b=true ∧ c=true ∧ chapter a t=true ∧ d.act=orderOf a ∧
    (∃ k, cash a t xs=some k ∧ n=a.cost.units-k) ∧
    ∃ r, claim v a t true true=some r ∧ r.debtor=d.act.fromWho.treasury ∧ r.creditor=a.claimant := by
  obtain ⟨h1,_,_,p⟩ := (alternatives ..).mp h
  simp only [documents,Bool.and_eq_true,beq_iff_eq,and_assoc] at h1
  have q := h1.2.1
  obtain ⟨r,s,_⟩ := (balance ..).mp p
  obtain ⟨⟨j,rfl,rfl,_⟩,_⟩ := (ground ..).mp s
  obtain ⟨k,_,w,_⟩ := against _ _ _ _ _ _ s
  exact ⟨rfl,rfl,j,q,paid _ _ _ _ _ _ _ p,r,s,by rw [q,k],w⟩
end Dogma.Edict.Treasury.Record
