import Dogma.PromiseNatural
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Personal.Promise.Natural

theorem stillOwed (c f t xs a k loss z r) (ok : read c f t xs a k loss=some z) :
    z.special=some r ↔
    a.agreed=.yes ∧ a.possible=.yes ∧ Authorized c f t ∧
    c.guaranty.totalPaymentLimit=none ∧
    ∃ n, Received f.debt t xs n ∧ n<f.debt.units ∧
    r=⟨c.guaranty.creditor,c.guaranty.surety,c.guaranty.id,f.debt.key,
      f.debt.object,f.debt.units-n⟩ := by
  obtain ⟨_,⟨n,p,b⟩,_,h,_⟩ := (read_iff ..).mp ok
  simp only [h,deliver_iff,←received_iff,(received_iff ..).mpr p,exists_eq_left',
    ←(settle_iff ..).mpr b,settle]
  repeat' (apply and_congr_right; intro)
  exact and_congr (by omega) Iff.rfl

theorem accepted (c f t xs a k loss z n) (ok : read c f t xs a k loss=some z)
    (p : Received f.debt t xs n) (full : f.debt.units≤n) :
    z.special=none ∧ z.account.openAmount=0 ∧ z.account.extra=n-f.debt.units := by
  obtain ⟨_,⟨u,q,b⟩,_,_,_⟩ := (read_iff ..).mp ok
  have ueq := ((received_iff ..).mpr q).symm.trans ((received_iff ..).mpr p)
  subst u
  have bal := (settle_iff ..).mpr b
  have closed : z.account.openAmount=0 := by rw [←bal]; exact Nat.sub_eq_zero_of_le full
  refine ⟨?_,closed,by rw [←bal]; rfl⟩
  cases h : z.special with
  | none => rfl
  | some r =>
    obtain ⟨_,_,_,_,m,h',short,_⟩ := (stillOwed _ _ _ _ _ _ _ _ _ ok).mp h
    have sameN := ((received_iff ..).mpr h').symm.trans ((received_iff ..).mpr p)
    omega

theorem workMoney (c f t xs a k loss z j r) (ok : read c f t xs a k loss=some z)
    (work : f.debt.object=.work j) (h : z.usual=.known (some r)) :
    ∃ d, loss=some d ∧ Within c ⟨f,f.debt,k,d,.damages⟩ t ∧
      r.asset=.money k ∧ 0<r.qty ∧ r.qty≤d := by
  rw [((read_iff ..).mp ok).2.2.1,ordinary,work] at h
  cases loss with
  | none =>
    change unpriced c f t k=.known (some r) at h
    unfold unpriced at h
    split at h <;> simp at h
  | some d =>
    obtain ⟨due,pos,rfl⟩ := (recover_iff ..).mp (Amount.known.inj h)
    exact ⟨d,rfl,due,rfl,pos,Nat.min_le_left ..⟩

theorem cashLedger (c f t xs a k loss z j) (ok : read c f t xs a k loss=some z)
    (cash : f.debt.object=.money j) :
    ∃ u, Receipts.evaluate c f j t xs=some u ∧
      z.account=u.account ∧ z.usual=.known u.request := by
  obtain ⟨⟨act,diff,_,born,ordered,ok'⟩,⟨n,paid,b⟩,e,_,_⟩ := (read_iff ..).mp ok
  let s := recover c (Receipts.remaining f j n) t
  refine ⟨⟨z.account,s⟩,(Receipts.evaluate_iff ..).mpr
    ⟨⟨act,cash,diff,born,ordered,ok'⟩,n,paid,b,rfl⟩,rfl,?_⟩
  rw [e,ordinary,cash,←(settle_iff ..).mpr b]
  rfl

theorem cashAgrees (c f t xs a k loss z j r) (ok : read c f t xs a k loss=some z)
    (cash : f.debt.object=.money j)
    (full : c.guaranty.covers .principal=true)
    (noLimit : c.guaranty.totalPaymentLimit=none)
    (agreed : a.agreed=.yes) (possible : a.possible=.yes) :
    z.special=some r ↔ z.usual=.known (some r) := by
  obtain ⟨⟨act,_⟩,⟨n,_,b⟩,e,d,_⟩ := (read_iff ..).mp ok
  have basis : Basis ⟨f,f.debt,j,z.account.openAmount,.principal⟩ := by
    intro _
    exact ⟨act,cash,by rw [←(settle_iff ..).mpr b];exact Nat.sub_le ..⟩
  simp only [e,ordinary,cash,Amount.known.injEq,recover_iff,d,deliver_iff,agreed,possible,
    Within,Authorized,basis,noLimit,full,amount,prepare,Option.map,Option.getD,
    Nat.min_self,true_and,and_assoc]
  <;> simp [basis]

end Dogma.Personal.Promise.Natural
