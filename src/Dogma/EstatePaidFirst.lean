import Dogma.EstateOptions
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.Personal.Transfer.Inheritance.File
open Collateral



def Full (b : Case) (e : Data) :=
  history b e=true ∧ b.payment.move.date.earlier e.death.happened=true ∧
  Mortal.permits e.nature .creditor .singular=true ∧
  b.payment.paid.attributed=b.payment.primary.b.units ∧
  amount b e≤room b e ∧
  Mortal.enforce (second b e) e.accepted b.cut e.known true false false=
    some (payable b e,.separate,room b e)
instance (b e) : Decidable (Full b e) := by unfold Full; infer_instance

def firstTransfer (b : Case) (e : Data) :=
  (titleOf b).bind fun z =>
  if Full b e then some (z.successor,amount b e,b.payment.primary.b.units-amount b e,room b e-amount b e)
  else none

theorem first_iff (b e q n u w) :
    firstTransfer b e=some (q,n,u,w) ↔
    (∃ z, titleOf b=some z ∧ q=z.successor) ∧ Proven b e ∧
    b.payment.move.date.earlier e.death.happened=true ∧
    Mortal.permits e.nature .creditor .singular=true ∧
    b.payment.paid.attributed=b.payment.primary.b.units ∧
    amount b e≤room b e ∧
    Mortal.acquire (second b e) e.accepted b.cut e.known true=some (payable b e) ∧
    e.accepted.heir≠b.payment.i.surety ∧ n=amount b e ∧
    u=b.payment.primary.b.units-n ∧ w=room b e-n := by
  cases h : titleOf b with
  | none => simp [firstTransfer,h]
  | some z =>
    have eq : Full b e ↔ Proven b e ∧ b.payment.move.date.earlier e.death.happened=true ∧
        Mortal.permits e.nature .creditor .singular=true ∧
        b.payment.paid.attributed=b.payment.primary.b.units ∧ amount b e≤room b e ∧
        Mortal.acquire (second b e) e.accepted b.cut e.known true=some (payable b e) ∧
        e.accepted.heir≠b.payment.i.surety := by
      rw [Full,Mortal.recovery,history_iff]
      apply and_congr_right;intro _
      apply and_congr_right;intro _
      apply and_congr_right;intro _
      apply and_congr_right;intro full
      simp [second,payable,inherited,full,room]
    simp only [firstTransfer,h,Option.bind_some]
    split
    · rename_i yes
      obtain ⟨a,c,d,m,j,t,r⟩ := eq.mp yes
      simp only [Option.some.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl,rfl,rfl⟩
        exact ⟨⟨z,rfl,rfl⟩,a,c,d,m,j,t,r,rfl,rfl,rfl⟩
      rintro ⟨⟨y,E,rfl⟩,_,_,_,_,_,_,_,rfl,rfl,rfl⟩
      cases E
      simp
    · rename_i no
      constructor
      · intro u; contradiction
      rintro ⟨_,a,c,d,m,j,t,r,_⟩
      exact False.elim (no (eq.mpr ⟨a,c,d,m,j,t,r⟩))

theorem fullyMoved (b e q n u w) (ok : firstTransfer b e=some (q,n,u,w)) :
    q=(second b e).debt ∧ q.creditor=b.payment.i.surety ∧
    q.units=b.payment.primary.b.units ∧ n+w=room b e ∧
    Mortal.balanceOf (second b e) e.accepted b.cut e.known true false false e.paid=some (u,w,0) := by
  obtain ⟨⟨z,h,rfl⟩,⟨_,trace,rows⟩,_,_,full,small,acq,diff,rfl,rfl,rfl⟩ :=
    (first_iff ..).mp ok
  obtain ⟨_,_,_,made⟩ := (Papers.convey_iff ..).mp h
  have same : z.successor=(second b e).debt := by
    rw [←made]
    simp [Transfer.made,second,basis,Cession.count,full]
  refine ⟨same,by rw [same];rfl,by rw [same];exact full,by omega,?_⟩
  have r : Mortal.enforce (second b e) e.accepted b.cut e.known true false false=
      some (payable b e,.separate,room b e) :=
    (Mortal.recovery ..).mpr ⟨acq,diff,.inl ⟨rfl,by simp [room,payable,full]⟩⟩
  rw [Mortal.amount]
  refine ⟨_,_,r,?_,rows,amount b e,(received_iff ..).mp rfl,?_⟩
  · cases trace with
    | cons _ _ t _ => exact t
  · simp only [payable,full,Nat.sub_eq_zero_of_le small]

end Dogma.Personal.Transfer.Inheritance.File
