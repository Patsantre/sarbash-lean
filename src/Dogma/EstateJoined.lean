import Dogma.EstateRecord
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Inheritance.File
open Collateral

def room (b : Case) (e : Data) :=
  min b.payment.primary.b.units (e.accepted.value-e.accepted.consumed)

theorem handover (b e y) (h : inspect b e=some y) :
    Mortal.enforce (original b e) e.accepted b.cut e.known true false false=
      some (inherited b e,.separate,room b e) := by
  obtain ⟨⟨ass,_,_⟩,x,z,t,_⟩ := (inspect_iff ..).mp h
  obtain ⟨_,_,law,_⟩ := (Papers.convey_iff ..).mp t
  obtain ⟨fo,s,_,_,_,_,_,_,positive,_⟩ := law
  obtain ⟨deb,cred,_⟩ := (selected ..).mp s
  have diff : b.payment.primary.b.debtor≠b.payment.primary.b.creditor := by
    rw [deb,cred]; exact Ne.symm fo.2.2.1
  obtain ⟨_,d,c,_,p,q,_,_,k,_⟩ := (ready_iff ..).mp x
  rw [Mortal.recovery]
  refine ⟨(Mortal.entitled ..).mpr ⟨b.payment.primary.b.units,
    (Mortal.transmitted ..).mpr ?_,ass,positive,rfl⟩,k,.inl ⟨rfl,rfl⟩⟩
  refine ⟨⟨diff,.nil,?_⟩,d,c,rfl,p,q,0,.start,by simp [original]⟩
  intro _ m; cases m

theorem chapters (b e y) (h : inspect b e=some y) :
    Mortal.surety (original b e) e.accepted b.cut e.known true false false
      (cap b) b.payment.paid.attributed (amount b e)=some y.2.2.2.2 := by
  rw [Mortal.equalTerms _ _ _ _ _ _ _ _ _ _ _ _ (handover _ _ _ h) rfl
    (((inspect_iff ..).mp h).2.1).2.2.2.2.2.2.2.2]
  obtain ⟨_,w,z,t,rfl⟩ := (inspect_iff ..).mp h
  exact qualified _ _ t (record b e).estate rfl w.2.2.1 ((ready_iff ..).mp w).2.2.1
    _ w.2.2.2.2.2.2.2.1


def second (b : Case) (e : Data) : Mortal.Case :=
  ⟨{b.payment.primary.b with creditor:=b.payment.i.surety,units:=b.payment.paid.attributed},
    e.nature,.debtor,e.death,[]⟩

theorem acquired (b e y) (h : inspect b e=some y) :
    (∃ z, titleOf b=some z ∧ z.successor=(second b e).debt) ∧
    Mortal.enforce (second b e) e.accepted b.cut e.known true false false=
      some (payable b e,.separate,Rank.possible (record b e).estate b.payment.paid.attributed) := by
  obtain ⟨⟨ass,_,_⟩,x,z,t,_⟩ := (inspect_iff ..).mp h
  obtain ⟨_,_,law,m⟩ := (Papers.convey_iff ..).mp t
  obtain ⟨fo,s,_,_,_,_,_,_,_,_,_,pay,_,small,_⟩ := law
  have positive := pay.2.2.2.2.2.2.2.1
  have diff : b.payment.primary.b.debtor≠b.payment.i.surety := by
    rw [((selected ..).mp s).1]; exact fo.1
  obtain ⟨_,d,c,_,p,q,_,_,_,k,_⟩ := (ready_iff ..).mp x
  refine ⟨⟨z,t,?_⟩,?_⟩
  · rw [←m]
    simp [made,second,basis,Cession.count,Nat.min_eq_right small]
  rw [Mortal.recovery]
  refine ⟨(Mortal.entitled ..).mpr ⟨b.payment.paid.attributed,
    (Mortal.transmitted ..).mpr ?_,ass,positive,rfl⟩,k,.inl ⟨rfl,rfl⟩⟩
  refine ⟨⟨diff,.nil,?_⟩,d,c,rfl,p,q,0,.start,by simp [second]⟩
  intro _ m; cases m

theorem after (b e y) (h : inspect b e=some y) :
    Mortal.balanceOf (second b e) e.accepted b.cut e.known true false false e.paid=
      some (y.2.2.2.2.2.2.2.2,y.2.2.2.2.2.2.2.1,0) := by
  have r := (acquired _ _ _ h).2
  obtain ⟨⟨_,t,q⟩,evidence,z,ok,rfl⟩ := (inspect_iff ..).mp h
  have a := (bounds _ _ ok).1
  have small : amount b e≤Rank.possible (record b e).estate b.payment.paid.attributed :=
    evidence.2.2.2.2.2.2.2.1
  rw [Mortal.amount]
  refine ⟨_,_,r,?_,q,amount b e,(received_iff ..).mp rfl,?_⟩
  · cases t with
    | cons _ _ t _ => exact t
  · simp only [a,Nat.sub_eq_zero_of_le small];rfl

end Dogma.Personal.Transfer.Inheritance.File
