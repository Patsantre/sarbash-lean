import Dogma.LoanGround

set_option autoImplicit false
namespace Dogma.Accelerate.LoanDemand
open DemandTime Personal.Period



structure Charge where
  contract : Bond
  payments : List (Item Delivery)
  asOf : Moment
  amount : Nat
  deriving Repr, DecidableEq

def attaches (f : File) (u : Moment) (i : Charge) :=
  i.contract == debt f && i.payments == f.paid && i.asOf == u &&
    (!f.loan.terms.interestFreeLoan || i.amount == 0)

def Attached (f : File) (u : Moment) (i : Charge) :=
  i.contract=debt f ∧ i.payments=f.paid ∧ i.asOf=u ∧
    (f.loan.terms.interestFreeLoan=false ∨ i.amount=0)

theorem attached_iff (f u i) : attaches f u i=true ↔ Attached f u i := by
  simp [attaches,Attached,and_assoc]

structure Asked where
  whenAt : Moment
  creditor : Person
  debtor : Person
  capital : Nat
  interest : Nat
  original : Moment
  deriving Repr, DecidableEq

def claim (f : File) (u : Moment) (i : Charge) : Asked :=
  let b := debt f
  ⟨u,b.creditor,b.debtor,(balance b u f.paid).openAmount,i.amount,f.loan.due⟩

def applyAt (v : Applies) (k : DemandTime.Clock) (f : File) (cut : Moment) (i : Charge) :
    Option Asked := do
  let u ← stamp k f.request
  if ready v f u cut && attaches f u i && decide (0 < (claim f u i).capital) then
    some (claim f u i)
  else none

def Lawful (v : Applies) (k : DemandTime.Clock) (f : File) (cut : Moment) (i : Charge) (z : Asked) :=
  stamp k f.request=some z.whenAt ∧ Conditions v f z.whenAt cut ∧ Attached f z.whenAt i ∧
    0 < z.capital ∧ (∃ n, Received (debt f) z.whenAt f.paid n ∧ n+z.capital=(debt f).units) ∧
    z.creditor=(debt f).creditor ∧ z.debtor=(debt f).debtor ∧
    z.interest=i.amount ∧ z.original=f.loan.due

theorem apply_iff (v k f cut i z) : applyAt v k f cut i=some z ↔ Lawful v k f cut i z := by
  simp only [applyAt,bind,Option.bind_eq_some,Lawful,← received_iff]
  constructor
  · rintro ⟨u,t,g⟩
    split at g
    · next h =>
      cases g
      simp only [Bool.and_eq_true,ready_iff,attached_iff,decide_eq_true_eq] at h
      refine ⟨t,h.1.1,h.1.2,h.2,⟨_,rfl,?_⟩,rfl,rfl,rfl,rfl⟩
      simp only [claim,balance,settle] at h ⊢
      omega
    · contradiction
  · rintro ⟨t,r,a,p,⟨n,h,l⟩,c,d,y,o⟩
    have eq : claim f z.whenAt i=z := by
      rw [← h] at l
      have x : (debt f).units - volume (debt f) z.whenAt f.paid=z.capital := by omega
      unfold claim
      simp only [balance,settle,x,← c,← d,← y,← o]
    exact ⟨_,t,by simp [eq,(ready_iff ..).mpr r,(attached_iff ..).mpr a,p]⟩

theorem original (v k f cut i z) (ok : applyAt v k f cut i=some z) (year : Nat → Nat) :
    year z.original.day=(termsAfter f.loan f.request cut year).guaranteeLast ∧
      z.whenAt.earlier z.original=true := by
  obtain ⟨_,⟨_,_,_,_,_,_,_,_,_,_,_,_,_,before,_⟩,_,_,_,_,_,_,g⟩ := (apply_iff ..).mp ok
  rw [g]
  exact ⟨rfl,before⟩

theorem strictImplies (k f cut i z) (ok : applyAt .both k f cut i=some z) :
    earlier f.loan f.request f.act cut=true ∧ z.debtor≠z.creditor ∧
    z.capital + volume (debt f) z.whenAt f.paid=(debt f).units := by
  obtain ⟨_,q,_,_,⟨n,h,b⟩,c,d,_,_⟩ := (apply_iff ..).mp ok
  rw [c,d,(received_iff ..).mpr h,Nat.add_comm]
  exact ⟨atDemand f z.whenAt cut q,q.1.2.2.2.1,b⟩

end Dogma.Accelerate.LoanDemand
