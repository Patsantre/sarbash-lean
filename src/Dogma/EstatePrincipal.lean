import Dogma.EstateTwoMoments
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Personal.Transfer.Inheritance.File.Principal
open Collateral Mortal.Pool

open Mortal

def unpaid (f : Mortal.Case) (d : Moment) := f.debt.units-volume f.debt d f.receipts
def heirDebt (f : Mortal.Case) (a : Assent) (c : Moment) :=
  {f.debt with debtor:=a.heir,units:=unpaid f c}



def Basis (f : Mortal.Case) (a : Assent) (c s : Moment) :=
  f.role=.debtor ∧ Good f c true ∧ f.debt.debtor=f.death.who ∧
  f.death.happened.through c=true ∧ f.shape.debtor.personal=false ∧
  f.shape.debtor.otherwise=false ∧ Accepted f.death a c s ∧ 0<unpaid f c

theorem inherited_iff (f a c s b) :
    (f.role=.debtor ∧ acquire f a c s true=some b) ↔
      Basis f a c s ∧ b=heirDebt f a c := by
  constructor
  · rintro ⟨h,k⟩
    obtain ⟨n,x,q,p,rfl⟩ := (entitled ..).mp k
    obtain ⟨v,who,time,_,m,l,r,got,eq⟩ := (transmitted ..).mp x
    rw [h] at who m l
    have size : unpaid f c=n := by rw [unpaid,(received_iff ..).mpr got,eq]
    refine ⟨⟨h,v,who,time,m,l,q,by rw [size];exact p⟩,?_⟩
    rw [passed,h,←size];rfl
  rintro ⟨⟨role,v,who,time,m,l,q,p⟩,rfl⟩
  refine ⟨role,(entitled ..).mpr ⟨unpaid f c,(transmitted ..).mpr ?_,q,p,?_⟩⟩
  · rw [role]
    exact ⟨v,who,time,rfl,m,l,_,(received_iff ..).mp rfl,rfl⟩
  rw [passed,role];rfl

def roomLeft (f : Mortal.Case) (a : Assent) (c : Moment) :=
  min (unpaid f c) (a.value-a.consumed)

theorem byHeir (f a c s xs u) :
    primary f a c s xs=some u ↔ Basis f a c s ∧ a.heir≠f.debt.creditor ∧
    Trace.Admissible (f.receipts++xs) ∧
    (∀ e ∈ xs, Qualifies (heirDebt f a c) e ∧ a.date.through e.time=true ∧ e.time.through c=true) ∧
    ∃ n, Received (heirDebt f a c) c xs n ∧
      (unpaid f c-n,roomLeft f a c-n,n-roomLeft f a c)=u := by
  rw [primary_iff]
  constructor
  · rintro ⟨role,b,acq,other,ad,ok,z⟩
    obtain ⟨k,rfl⟩ := (inherited_iff ..).mp ⟨role,acq⟩
    exact ⟨k,other,ad,ok,z⟩
  rintro ⟨h,other,ad,ok,z⟩
  exact ⟨h.1,_,((inherited_iff ..).mpr ⟨h,rfl⟩).2,other,ad,ok,z⟩

theorem atStart (f a c s z) :
    primary f a c s []=some z ↔
    Basis f a c s ∧ a.heir≠f.debt.creditor ∧ z=(unpaid f c,roomLeft f a c,0) := by
  rw [byHeir]
  constructor
  · rintro ⟨valid,diff,_,_,n,k,rfl⟩
    cases k
    exact ⟨valid,diff,by simp⟩
  rintro ⟨valid,diff,rfl⟩
  rw [List.append_nil]
  refine ⟨valid,diff,valid.2.1.2.1,?_,0,Received.start,by simp⟩
  intro x m;cases m

theorem together (f a c s) (ok : Basis f a c s) :
    enforce f a c s true false false=some (heirDebt f a c,.gone,0) ↔ a.heir=f.debt.creditor := by
  rw [Mortal.identity]
  have acq := ((inherited_iff ..).mpr ⟨ok,rfl⟩).2
  simp only [acq,ok.1,if_true,true_and,and_true]
  rfl

theorem successor (b e z) (ok : successive b e=some z) :
    primary (second b e) e.accepted b.cut e.known e.paid=
      some (z.outstanding,z.collectible,0) := (originalAndCurrent _ _ _ ok).2.2.2.2.2.2.2.2.2.2.2
end Dogma.Personal.Transfer.Inheritance.File.Principal
