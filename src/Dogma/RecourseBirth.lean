import Dogma.TransferFiling
import Dogma.BackingKinds





set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.Personal.Transfer.RecourseBirth
open Collateral Prescription Prescription.Filing

def owed (f : Fund) (k : Key) : Bond :=
  ⟨k,f.primary.b.deal,f.paid.delivery.uid,.recourse,
    f.primary.b.debtor,f.i.surety,.doAct,f.primary.b.object,f.paid.attributed⟩

def inquire (b : Case) (k : Key) : Option Bond :=
  let f := b.payment
  if Papers.bound f b.claim b.paid && authentic f b.cut &&
      f.primary.b.basis==.agreement && f.paid.attributed==f.primary.b.units &&
      decide (Filing.available .substitute b k)
  then some (owed f k) else none

def Settled (b : Case) (k : Key) :=
  let f := b.payment
  Papers.bound f b.claim b.paid=true ∧ Law f b.cut ∧
  f.primary.b.basis=.agreement ∧ f.paid.attributed=f.primary.b.units ∧
  k≠f.i.id ∧ k≠f.primary.b.key ∧ f.primary.terms.security≠some k

theorem inquire_iff (b k q) :
    inquire b k=some q ↔ Settled b k ∧ owed b.payment k=q := by
  simp [inquire,Settled,authentic_iff,Filing.available,and_assoc]

theorem originOf {b k q} (h : inquire b k=some q) :
    let f := b.payment
    let d := f.paid.delivery
    q.key=k ∧ q.key≠f.primary.b.key ∧ q.basis=.recourse ∧ q.basis≠f.primary.b.basis ∧
    q.debtor=f.i.debtor ∧ q.creditor=d.what.giver ∧ q.creditor=f.i.surety ∧
    q.source=d.uid ∧ q.deal=d.deal ∧ d.time=f.move.date ∧ q.object=d.what.object ∧
    q.units=f.primary.b.units ∧ 0<q.units ∧ q.units≤d.what.units := by
  obtain ⟨⟨_,law,g,t,_,ne,_⟩,rfl⟩ := (inquire_iff ..).mp h
  obtain ⟨_,sel,_,_,_,_,_,_,_,_,⟨_,m,_⟩,paid,_⟩ := law
  obtain ⟨_,d,u,_,a,_,o,n,v⟩ := paid
  exact ⟨rfl,ne,rfl,by simp [owed,g],((selected ..).mp sel).1,m.trans a.symm,rfl,
    rfl,u.symm,d,o.symm,t,n,v⟩




theorem comparison {b k q z} (h : inquire b k=some q) (ok : titleOf b=some z) :
    z.held=0 ∧ z.successor.debtor=q.debtor ∧ z.successor.creditor=q.creditor ∧
    z.successor.units=q.units ∧ z.successor.key≠q.key ∧
    z.successor.basis=.agreement ∧ z.date=b.payment.paid.delivery.time ∧
    identity .substitute z k=(q.key,none,none) ∧
    ∀ d, origin .substitute z d=b.payment.paid.delivery.time.day := by
  have w := originOf h
  obtain ⟨⟨_,_,g,t,_,ne,_⟩,rfl⟩ := (inquire_iff ..).mp h
  obtain ⟨_,_,_,rfl⟩ := (Papers.convey_iff ..).mp ok
  have time := w.2.2.2.2.2.2.2.2.2.1
  simp [made,basis,Cession.count,owed,identity,origin,g,t,Ne.symm ne,time]



def deadline (b : Case) (k n : Nat) (w : Writ) : Option (Nat × Nat × Bool) := do
  let q ← inquire b k
  let u := b.payment.paid.delivery.time
  if decide (0<n) && w.key==q.key && w.byWhom==q.creditor && w.against==q.debtor &&
      u.earlier w.filed && w.filed.through b.cut then
    some (u.day,u.day+n,decide (w.filed.day<u.day+n)) else none

theorem deadline_iff (b k n w d e j) :
    deadline b k n w=some (d,e,j) ↔
    ∃ q, Settled b k ∧ owed b.payment k=q ∧ 0<n ∧ w.key=q.key ∧
      w.byWhom=q.creditor ∧ w.against=q.debtor ∧
      b.payment.paid.delivery.time.earlier w.filed=true ∧ w.filed.through b.cut=true ∧
      b.payment.paid.delivery.time.day=d ∧ d+n=e ∧ (j=true ↔ w.filed.day<e) := by
  simp only [deadline,bind,Option.bind_eq_some,inquire_iff,Defects.if_result,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq,Option.some.injEq,Prod.mk.injEq,and_assoc]
  constructor
  · rintro ⟨q,h,g,a,c,p,r,u,v,rfl,rfl,rfl⟩
    exact ⟨q,h,g,a,c,p,r,u,v,rfl,rfl,by simp⟩
  · rintro ⟨q,h,g,a,c,p,r,u,v,rfl,rfl,z⟩
    exact ⟨q,h,g,a,c,p,r,u,v,rfl,rfl,by apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; exact z.symm⟩

end Dogma.Personal.Transfer.RecourseBirth
