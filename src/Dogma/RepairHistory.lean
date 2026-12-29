import Dogma.RepairPay

set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.History

theorem opening (k : Billing.Order) (t)
    (s : Billing.legal k t=true) :
    Missing k.c k.j.start ∧ Trace.Admissible (prior k.c t) ∧
      ∀ y∈prior k.c t,k.opening.uid≠y.uid := by
  obtain ⟨h,_,_,_,_,_,_,_,_,_,_,_,_,_,e,r⟩ := (signature ..).mp s
  exact ⟨h.1,r,e⟩

theorem finalWork (k : Billing.Order) (m a t)
    (s : Billing.finished k m a t=true) :
    ∀ y∈prior k.c t,k.opening.uid≠y.uid ∧ a.uid≠y.uid := by
  obtain ⟨h,_,_,_,_,p,_⟩ := (actual ..).mp s
  have z := (opening k t ((signature ..).mpr h)).2.2
  exact fun y g => ⟨z y g,p y g⟩

theorem money (v k w t n) (a : Billing.amount v k w t=some n) :
    ∀ y∈prior k.c t,w.invoice.uid≠y.uid ∧
      (∀ e∈Billing.present w t,e.uid≠y.uid) := by
  obtain ⟨⟨_,_,_,p,q,_⟩,_⟩ := (Billing.cost ..).mp a
  exact fun y h => ⟨p y h,fun e g => q e g y h⟩

theorem fullLoss (x : Rights.Case) (u b n)
    (q : (b,n)∈Rights.amounts u x) :
    ∀ e∈x.order.c.history,e.time.through x.asOf=true →
      ¬Qualifies x.order.c.q.debt (creditedAs x.order.c.q.debt e) := by
  have v := ((Rights.values ..).mp q).1.2.1
  exact (Rights.noReceipt ..).mp ((Bool.and_eq_true ..).mp v).1

theorem collision (u x ys t b r) (q : (b,r)∈Pay.answers u x ys t) :
    ∀ p∈Pay.before ys t,∀ a∈prior x.order.c t,p.paid.uid≠a.uid := by
  have stable := ((Pay.rights ..).mp q).1
  intro p h a f
  exact stable.2.2.1 p.paid (List.mem_map.mpr ⟨p,h,rfl⟩) a f

end Dogma.Redress.Replacement.Repair.History
