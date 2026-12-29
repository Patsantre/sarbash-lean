import Dogma.RecourseCover
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Dogma.Personal.Transfer.RecourseBirth
open Collateral Prescription Prescription.Filing




theorem writ {b k q z} (h : inquire b k=some q) (ok : titleOf b=some z)
    (f n : Nat) (w : Writ) (start : f≤z.date.day) (d : Nat) (j : Bool) :
    deadline b k n w=some (d,d+n,j) ↔
      answer .substitute b k f n w []=some ((k,none,none),d,j) := by
  obtain ⟨t,u,v,_,a,_,time,id,orig⟩ := comparison h ok
  have avail : Filing.available .substitute b k := by
    obtain ⟨⟨_,_,_,_,y⟩,_⟩ := (inquire_iff ..).mp h
    exact fun _ => y
  have key : q.key=k := (originOf h).1
  have neq : z.successor.key≠k := key ▸ a
  have cond : Proper .substitute z k f n w b.cut [] ↔
      0<n ∧ w.key=q.key ∧ w.byWhom=q.creditor ∧ w.against=q.debtor ∧
      b.payment.paid.delivery.time.earlier w.filed=true ∧ w.filed.through b.cut=true := by
    simp [Proper,id,v,u,t,neq,series,←time,start,and_left_comm,and_comm,and_assoc]
  rw [deadline,h,answer,ok]
  simp only [bind,Option.bind,orig,id,key,avail,and_true]
  by_cases y : Proper .substitute z k f n w b.cut []
  · obtain ⟨a,b,c,e,g,k⟩ := cond.mp y
    simp [y,a,b,c,e,g,k,renew,key]
    exact fun v _ => congrArg (·+n) v
  · have no := mt cond.mpr y
    simp only [if_neg y]
    simp [no,←key,and_assoc]

theorem fullPeriod {b k q} (h : inquire b k=some q) (n : Nat) (w : Writ) (d e : Nat) :
    deadline b k n w=some (d,e,true) →
      d=b.payment.paid.delivery.time.day ∧ e=d+n ∧ w.filed.day<e ∧ w.key≠b.payment.primary.b.key := by
  intro g
  obtain ⟨p,x,y,_,c,_,_,_,_,a,z,t⟩ := (deadline_iff ..).mp g
  have eq : q=p := Option.some.inj (h.symm.trans ((inquire_iff ..).mpr ⟨x,y⟩))
  rw [←eq] at c
  exact ⟨a.symm,z.symm,t.mp rfl,by rw [c]; exact (originOf h).2.1⟩
end Dogma.Personal.Transfer.RecourseBirth
