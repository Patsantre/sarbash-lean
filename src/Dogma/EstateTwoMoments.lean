import Dogma.EstateQualified
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Personal.Transfer.Inheritance.File
open Collateral Mortal.Pool




structure Course where
  beforeDeath : Bond
  afterAcceptance : Bond
  paid : Nat
  outstanding : Nat
  collectible : Nat
  deriving Repr, DecidableEq

def successive (b : Case) (e : Data) :=
  (firstTransfer b e).map fun (q,n,u,w) =>
    Course.mk q {q with debtor:=e.accepted.heir} n u w

theorem successive_iff (b e z) : successive b e=some z ↔
    firstTransfer b e=some (z.beforeDeath,z.paid,z.outstanding,z.collectible) ∧
    z.afterAcceptance={z.beforeDeath with debtor:=e.accepted.heir} := by
  cases z
  cases h : firstTransfer b e with
  | none => simp [successive,h]
  | some a =>
    obtain ⟨q,n,u,w⟩ := a
    simp only [successive,h,Option.map_some,Option.some.injEq,Course.mk.injEq,Prod.mk.injEq]
    constructor <;> rintro ⟨⟨⟩,_,_⟩ <;> simp_all

theorem originalAndCurrent (b e z) (a : successive b e=some z) :
    z.beforeDeath=(second b e).debt ∧ z.beforeDeath.debtor=b.payment.primary.b.debtor ∧
    z.beforeDeath.creditor=b.payment.i.surety ∧
    z.afterAcceptance=payable b e ∧ z.afterAcceptance.debtor=e.accepted.heir ∧
    z.afterAcceptance.creditor=b.payment.i.surety ∧
    z.beforeDeath.debtor≠z.afterAcceptance.debtor ∧
    z.afterAcceptance.debtor≠z.afterAcceptance.creditor ∧
    Mortal.acquire (second b e) e.accepted b.cut e.known true=some z.afterAcceptance ∧
    z.paid+z.outstanding=b.payment.primary.b.units ∧
    z.paid+z.collectible=room b e ∧
    Mortal.balanceOf (second b e) e.accepted b.cut e.known true false false e.paid=
      some (z.outstanding,z.collectible,0) := by
  obtain ⟨h,c⟩ := (successive_iff ..).mp a
  obtain ⟨k,_,_,s,t⟩ := fullyMoved _ _ _ _ _ _ h
  obtain ⟨_,⟨ass,_,_⟩,_,_,_,_,acq,dist,n,u,_⟩ := (first_iff ..).mp h
  obtain ⟨_,out,_⟩ := (Mortal.entitled ..).mp acq
  have death : b.payment.primary.b.debtor=e.death.who :=
    ((Mortal.transmitted ..).mp out).2.1
  have cur : z.afterAcceptance=payable b e := by rw [c,k];rfl
  rw [cur,k]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,dist,acq,?_,s,t⟩
  · exact Ne.symm (death ▸ ass.2.2.1)
  · have v : room b e≤b.payment.primary.b.units := Nat.min_le_left ..
    omega

theorem distinctHeir (b e q n u w v) (h : firstTransfer b e=some (q,n,u,w)) :
    (∃ y xs, report b e v=some (y,xs)) ↔ e.accepted.heir≠b.payment.primary.b.creditor := by
  constructor
  · rintro ⟨y,xs,ok⟩
    exact (differentSides _ _ _ _ _ ok).2.2.1
  intro other
  obtain ⟨⟨z,t,_⟩,proof,_,pass,full,lim,acq,diff,_⟩ := (first_iff ..).mp h
  obtain ⟨_,s,ass,_⟩ := (Mortal.entitled ..).mp acq
  obtain ⟨_,death,when,_,p,r,_⟩ := (Mortal.transmitted ..).mp s
  obtain ⟨_,_,heir,_,_,_,_,_,yes,small⟩ := ass
  have d : b.payment.primary.b.debtor=e.death.who := death
  have live : amount b e≤b.payment.paid.attributed := full.symm ▸ (Nat.le_min.mp lim).1
  have share : amount b e + e.accepted.consumed≤e.accepted.value := by
    have k := (Nat.le_min.mp lim).2
    omega
  have ready : Ready b (record b e) :=
    (ready_iff ..).mpr ⟨rfl,d,when,rfl,p,r,yes,by rw [d];exact heir,other,diff,small,live,share,pass⟩
  refine ⟨_,_,(reported ..).mpr ⟨(inspect_iff ..).mpr ⟨proof,ready,z,t,rfl⟩,rfl⟩⟩

theorem paidBefore (b e v y xs) (h : report b e v=some (y,xs))
    (before : b.payment.move.date.earlier e.death.happened=true)
    (all : b.payment.paid.attributed=b.payment.primary.b.units) :
    ∃ z, successive b e=some z := by
  have ok := ((reported ..).mp h).1
  obtain ⟨proof,ready,z,t,_⟩ := (inspect_iff ..).mp ok
  obtain ⟨pass,_,_,dist⟩ := differentSides _ _ _ _ _ h
  have k := ready.2.2.2.2.2.2.2.1
  have small : amount b e≤room b e := by rw [all] at k;exact k
  have acq := ((Mortal.recovery ..).mp (acquired _ _ _ ok).2).1
  refine ⟨⟨z.successor,{z.successor with debtor:=e.accepted.heir},amount b e,
    b.payment.primary.b.units-amount b e,room b e-amount b e⟩,(successive_iff ..).mpr ⟨(first_iff ..).mpr ⟨⟨_,t,rfl⟩,proof,before,pass,
    all,small,acq,dist,rfl,rfl,rfl⟩,rfl⟩⟩

end Dogma.Personal.Transfer.Inheritance.File
