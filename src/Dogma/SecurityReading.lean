import Dogma.SecuredInventory
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Competition.Selected
open Replacement Replacement.Benefit Cession.Bundle





structure File where
  f : Facts
  meaning : Meaning
  transition : Replacement.Reading
  priority : Priority
  limit : Limits
  terms : Attributes
  collateral : Satellite
  funds : Nat
  deriving Repr

def token (q : File) :=
  extract q.meaning q.transition q.f q.limit q.terms

def divide (q : File) :=
  if agrees q.meaning q.f then
    Book.usingSecurity q.priority q.f q.transition q.limit q.terms q.collateral q.funds
  else []

def attached (q : File) :=
  q.terms.security=some q.collateral.term.key ∧ secures q.collateral.kind=true ∧
    Attached (Cession.Third.move q.f q.f.act.uid) q.collateral ∧
    Cession.Bundle.take .together q.collateral.term=(related q.limit q.terms).isSome ∧
      Book.grounds q.limit q.collateral.term=true

def Entitled (q : File) (b : Both) :=
  attached q ∧ ∃ n p,q.collateral.amount=some n ∧ token q=some p ∧
    Fits q.priority ⟨p.remaining,p.acquired.units⟩ p.terms.security.isSome n q.funds b

theorem permitted (q b) : b∈divide q ↔ Entitled q b := by
  by_cases ok : agrees q.meaning q.f=true
  · have v := (agrees_iff ..).mp ok
    have k : Compatible .someValue q.f ∨ Compatible .equivalent q.f := by
      cases m : q.meaning <;> simp [m] at v <;> exact (by first | left;exact v | right;exact v)
    simp [divide,ok,Book.assessed,Entitled,attached,token,produced,v,cleared_iff,k,and_assoc]
  · have n : ¬ Compatible q.meaning q.f := by simpa [agrees_iff] using ok
    simp [divide,ok,Entitled,token,produced,n]

theorem proofOfClaim (q b) (h : b∈divide q) :
    ∃ n p,linked q.meaning q.transition q.f=some (.entitled n) ∧
      Follows q.limit q.f.bond n ∧ q.terms.due=q.f.t.due ∧
      Content q.f q.limit q.terms n p ∧
      b.security.old+b.money.old+b.shortfall.original=p.remaining ∧
      b.security.fresh+b.money.fresh+b.shortfall.successor=p.acquired.units ∧
      p.remaining+p.acquired.units≤q.f.bond.units := by
  obtain ⟨_,cap,p,_,m,a⟩ := (permitted ..).mp h
  obtain ⟨n,u,v,w,_,c⟩ := (authorized ..).mp m
  obtain ⟨r,s,_⟩ := stock ((both_iff ..).mpr a)
  exact ⟨n,p,u,v,w,c,r,s,(extent _ _ _ _ _ _ m).1⟩

theorem rulesOut (q) (h : token q=none) : divide q=[] := by
  cases k : divide q with
  | nil => rfl
  | cons a as =>
    obtain ⟨_,_,_,_,t,_⟩ := (permitted q a).mp (by simp [k])
    rw [h] at t;contradiction

def inventory (q : File) (i : Attach.Inventory) :=
  if agrees q.meaning q.f then
    Attach.presented q.priority q.f q.transition q.limit q.terms i q.collateral q.funds
  else []

theorem deposited (q i b) : b∈inventory q i ↔
    (∃ p,Attach.audit q.transition q.f q.limit q.terms i=some p) ∧
       Attach.entry i q.terms=some q.collateral ∧ Entitled q b := by
  rw [←permitted]
  cases h : agrees q.meaning q.f <;> simp [inventory,divide,h,Attach.admissible]

theorem consistent (q i b) (h : b∈inventory q i) :
    ∃ p,Attach.audit q.transition q.f q.limit q.terms i=some p ∧ token q=some p := by
  obtain ⟨⟨p,u⟩,_,_,_,z,_,v,_⟩ := (deposited ..).mp h
  have a := ((cleared_iff ..).mp (((Attach.readback ..).mp u).2.1)).2
  have k := ((produced ..).mp v).2
  have e := Option.some.inj (a.symm.trans k)
  exact ⟨p,u,e.symm ▸ v⟩

def inspect (q : File) :=
  (linked q.meaning q.transition q.f, token q, divide q)

theorem allReadings (f r l x v s funds b) :
    b∈Book.usingSecurity v f r l x s funds ↔
      ∃ m,b∈divide ⟨f,m,r,v,l,x,s,funds⟩ := by
  constructor
  · intro h
    obtain ⟨_,_,_,_,_,_,p,_,w,_⟩ := (Book.assessed ..).mp h
    obtain ⟨m,a⟩ := (byReading ..).mp w
    have u := (agrees_iff ..).mpr ((produced ..).mp a).1
    exact ⟨m,by simpa [divide,u] using h⟩
  · rintro ⟨m,h⟩
    cases a : agrees m f <;> simp [divide,a] at h
    exact h

end Dogma.Competition.Selected
