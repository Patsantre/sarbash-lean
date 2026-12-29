import Dogma.CessionBankBudget
set_option autoImplicit false
namespace Dogma.Cession.Bank.Price
theorem final_iff (u v rate p c t xs b q k) :
    finish u v rate p c t xs b=some (q,k) ↔
    (∃ z, itemized u.placement u.banks rate u.order p c t v b=some z ∧ z.postedTo=q) ∧
    valid u t xs=true ∧
    (∀ e ∈ byDate xs t, e.time≠p.booked ∧ e.uid≠p.id) ∧
    Cost.review v .item (subject u) t (receipts u p c t xs)=some k := by
  cases h : itemized u.placement u.banks rate u.order p c t v b with
  | none => simp [finish,h]
  | some z =>
    cases g : Cost.review v .item (subject u) t (receipts u p c t xs) <;>
      simp [finish,h,g,List.all_eq_true] <;> simp [and_assoc,and_left_comm,and_comm]

theorem oneStage {u v rate p c t xs b q k} (h : finish u v rate p c t xs b=some (q,k)) :
    (∀ a, anticipated u v t xs≠some a) ∧
    ∀ person n, Cost.demand k u.placement.m.debtor person u.placement.unit n=true ↔
      (person=u.placement.m.old ∨ person=u.placement.m.next) ∧ 0<n ∧ n≤k.openSum := by
  obtain ⟨⟨z,j,_⟩,_,_,f⟩ := (final_iff ..).mp h
  obtain ⟨_,_,_,_,a,_⟩ := (statement ..).mp j
  obtain ⟨j,_⟩ := (credited_iff ..).mp a
  obtain ⟨_,_,_,_,l,_⟩ := (booked_iff ..).mp j
  constructor
  · intro y r
    have g := (proposal r).2.2.2
    simp only [Moment.before_iff,Moment.through_iff] at l g
    omega
  · intro g n
    simp [Cost.parties _ _ _ _ _ _ _ _ _ _ f,subject,source,stage]

theorem noRepeat {u v rate p c t xs b q k} (h : finish u v rate p c t xs b=some (q,k))
    (person n) (d : Cost.demand k u.placement.m.debtor person u.placement.unit n=true) :
    let a := Cost.totals v (subject u) t (receipts u p c t xs)
    a.old+a.buyer+n≤a.positive :=
  Cost.partialPay _ _ _ _ _ _ _ _ _ _ ((final_iff ..).mp h).2.2.2 d

theorem oldPayments (u v rate p c t xs b q k r) (h : finish u v rate p c t xs b=some (q,k)) :
    finish {u with proposal:=r} v rate p c t xs b=some (q,k) := h
end Dogma.Cession.Bank.Price
