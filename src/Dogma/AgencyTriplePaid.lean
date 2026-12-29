import Dogma.AgencyTripleAudit
set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.Postings.Triple
open Agency.Posted Agency.Ledger

theorem once (u v x a t b r) (h : (b,r)∈review u v x a t) (k) :
    count k (originals a t)≤1 := by
  have p := ((rules ..).mp h).1.2.2.2.2.1
  rw [←allCount]
  exact countedOnce _ _ p

theorem entered (u v x a t b r) (h : (b,r)∈review u v x a t) (e)
    (i : e∈Pay.before a.details t) :
    ∃ y∈payments t a, e.paid.uid=y.uid ∧ e.paid.time=y.time ∧ e.paid.deal=y.deal ∧
      e.paid.what.object=y.what.object ∧ e.paid.what.units=y.what.units := by
  have c := ((rules ..).mp h).1.2.2.2.1
  obtain ⟨m,k,_,_,q,_,d,y,j,l,p,w⟩ := sourceOf _ _ _ _ c e i
  have z : y∈wires m t := (Agency.Ledger.available _ _ _ q.2.1).mpr ⟨j,p ▸ d⟩
  exact ⟨y,(Joint.collect ..).mpr ⟨m,k,z⟩,l,p,w⟩

theorem invoicePaid (u v x a t b r) (h : (b,r)∈review u v x a t) (m e)
    (g : a.supplier=some m) (i : x.expense=some e) :
    ∃ p, (claim v x a t).expense=some p ∧ p.cost.invoice=e.cost.invoice ∧
    p.cost.payments=credits v t m ∧
    Billing.used p.cost t=total v m.receiver (known m.paths t) t := by
  obtain ⟨_,_,j,_⟩ := ((rules ..).mp h).1
  simp only [Invoice,g,i,Option.some.injEq] at j
  have k : Bound (Billing.owed e.cost.invoice) m e.cost.invoice.time t := by
    rcases j with ⟨w,_⟩|⟨z,d,rfl,rfl,k,_⟩
    · contradiction
    exact k
  refine ⟨{e with cost:={e.cost with payments:=credits v t m}},?_,rfl,rfl,?_⟩
  · simp [claim,scenario,prepare,i,g]
  change volume (Billing.owed e.cost.invoice) t ((credits v t m).filter fun p => p.time.through t)=_
  rw [←amount v _ _ _ _ k]
  generalize credits v t m=xs
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    cases j : p.time.through t <;> simp [volume,j,ih]

theorem paidOnce (u v x a t b r) (h : (b,r)∈review u v x a t) :
    x.liable.allows b=true ∧ r.balance+r.applied=r.due ∧
    r.applied+r.repeated=r.sent ∧
    (r.repeated=0 ↔ EventKeys.Unique (Pay.assigned (Pay.before a.details t))) := by
  obtain ⟨_,_,l,k,rfl⟩ := (rules ..).mp h
  exact ⟨l,Pay.accounts _ _ _ _ k⟩

theorem noOtherUse (u v x a t b r) (h : (b,r)∈review u v x a t) (e)
    (i : e∈wires a.work t) (f) (j : f∈payee a t ∨ f∈payments t a)
    (ne : e≠f) : e.uid≠f.uid ∧ e.time≠f.time := by
  have k := noReuse _ _ _ ((rules ..).mp h).1.2.2.2.2 e f
    ((combined ..).mpr (.inl i)) ((combined ..).mpr (.inr ((combined ..).mpr j)))
  exact ⟨fun q => ne (k (.inl q)),fun q => ne (k (.inr q))⟩
end Dogma.Redress.Replacement.Repair.Postings.Triple
