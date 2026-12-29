import Dogma.EstateResidual



set_option autoImplicit false
namespace Dogma.Personal.Transfer.Heirs.Residual
open Promise Promise.Portfolio

def payment (c : Cover) (x : DebtBalance) (d : Replacement.Attributes)
    (a t : Moment) (e : Item Delivery) (f : File) (ps : List (Item Delivery)) :=
  if listed c x a f ps && prior t ps==prior a ps && EventKeys.disjoint (prior a ps) [e] &&
      Mortal.permits f.shape .creditor .singular
  then Single.process c x d a t e else none

theorem connected (c x d a t e f ps w z) :
    payment c x d a t e f ps=some (w,z) ↔
      listed c x a f ps=true ∧ prior t ps=prior a ps ∧ (∀ p ∈ prior a ps, p.uid≠e.uid) ∧
      Mortal.permits f.shape .creditor .singular=true ∧
      Single.process c x d a t e=some (w,z) := by
  have test (b : Bool) (v : Option (Routes.Tape.Balance × Transfer.Result)) :
      (if b then v else none)=some (w,z) ↔ b=true ∧ v=some (w,z) := by cases b <;> simp
  rw [payment,test]
  simp [EventKeys.disjoint_iff,and_assoc]

theorem parties (c x d a t e f ps w z r) (h : payment c x d a t e f ps=some (w,z))
    (m : r ∈ f.rows) :
    Mortal.acquire (record x a f ps) r.grant a a true=some (came x r) ∧
    against z r={came x r with creditor:=c.guaranty.surety,units:=z.successor.units} ∧
    (against z r).debtor≠(against z r).creditor ∧
    Mortal.limit (record x a f ps) r.grant (against z r)=min z.successor.units (usable r) := by
  obtain ⟨ok,_,_,_,orig⟩ := (connected ..).mp h
  obtain ⟨_,take,_,apart,_⟩ := (each _ _ _ _ _ ok).2.2 _ m
  have id := (Single.identity _ _ _ _ _ _ _ _ orig).1
  have agree : against z r={came x r with creditor:=c.guaranty.surety,units:=z.successor.units} := by
    unfold against
    conv => lhs; rw [id]
    rfl
  refine ⟨take,agree,?_,?_⟩
  · rw [agree]; exact apart
  rfl

theorem whole (c x d a t e f ps w z) (h : payment c x d a t e f ps=some (w,z)) :
    (∃ n, Received x.principal a (prior a ps) n ∧ n+z.held+z.successor.units=x.principal.units) ∧
    z.successor.units+w.excessP=e.what.units ∧
    (∀ ys, division z f ys=true → leftSum ys+rightSum ys≤estate f) ∧
    ((∃ ys, division z f ys=true ∧ leftSum ys=z.held ∧ rightSum ys=z.successor.units)
      ↔ x.due≤estate f) := by
  obtain ⟨ok,_,_,_,orig⟩ := (connected ..).mp h
  obtain ⟨_,_,n,rec,sz,_⟩ := paid _ _ _ _ _ ok
  obtain ⟨_,_,_,_,_,q,_,old,_⟩ := Single.credited _ _ _ _ _ _ _ _ orig
  refine ⟨⟨n,rec,by omega⟩,q,fun ys v => (joint _ _ _ v).2.2,?_⟩
  rw [feasible]
  omega
end Dogma.Personal.Transfer.Heirs.Residual
