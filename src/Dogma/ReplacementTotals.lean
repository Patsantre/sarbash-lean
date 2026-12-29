import Dogma.ReplacementSet
set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook
open EventKeys (Unique)

theorem selfExpense {r x us b z} (ok : (b,z) ∈ read r x us)
    (own : x.order.j.way = .self) (i : Item Billing.Invoice) (m : i ∈ x.bills) :
    i.what.materials = true ∨ ∃ u ∈ us, Rental x i u := by
  obtain ⟨_,_,_,h,_,_⟩ := every ok i m
  simp [Supported,own] at h
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem hired {r x us b z} (ok : (b,z) ∈ read r x us) (p)
    (job : x.order.j.way = .hire p) :
    allPrices x = x.order.j.amount ∧ x.bills ≠ [] ∧
      ∀ i ∈ x.bills, i.what.supplier = p ∧ i.what.materials = false := by
  obtain ⟨_,has,a⟩ := ((reads ..).mp ok).1.1.2.2 p job
  refine ⟨a,has,?_⟩
  intro i m
  obtain ⟨_,_,_,h,_,_⟩ := every ok i m
  simp [Supported,job] at h
  exact h.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem distinctLines (r x us b) (h : Proven r x us) :
    ∀ d ∈ parts r x b, Unique d.pieces := by
  intro d hd
  rcases (part_iff ..).mp hd with ⟨_,i,hi,c,hc,k,rfl⟩|⟨_,a,m,rfl⟩
  · exact (h.2.2.2 _ ((File.expenses_iff ..).mpr ⟨i,hi,c,hc,k,rfl⟩)).2.2.2.2.1
  exact (h.2.2.1.1.2.2.2.2 a m).2.2.1

theorem sumAll (r x us b) (h : Proven r x us) :
    (Shares.all (parts r x b)).length = gross r x b := by
  have a := lengths (x.expenses r.view) material
    (fun i => Billing.net r.view i.cost x.assessed) (fun i m => (h.2.2.2 i m).2.2.2.2.2.1)
  have c := lengths (x.others r.labor) harm (fun i => i.loss.units)
    (fun i m => (h.2.2.1.1.2.2.2.2 i m).2.2.2)
  rw [parts,size,gross]
  cases b <;> cases q : r.basis <;> simp only [q,if_true,if_false,Bool.false_eq_true,a,c]
    <;> simp [a,c] <;> rfl

theorem addition (r x us b z) (h : (b,z) ∈ read r x us) :
    z.due ≤ gross r x b ∧ (z.due = gross r x b ↔ Apart (parts r x b)) ∧
    (z.due < gross r x b ↔ ¬ Apart (parts r x b)) := by
  obtain ⟨k,_,_,a⟩ := (reads ..).mp h
  have q := Shares.capped (Shares.all (parts r x b))
  rw [← sumAll r x us b k,a.1,Shares.covered, Shares.amount,
    separate _ (distinctLines _ _ _ _ k)]
  refine ⟨q,Iff.rfl,?_⟩
  rw [← separate _ (distinctLines r x us b k),← Shares.amount]
  omega

theorem allocation (r x us b z) (h : (b,z) ∈ read r x us) :
    z.balance + z.applied = z.due ∧ z.applied + z.repeated = z.sent ∧
    (z.applied = z.sent ↔ Unique (Pay.assigned x.paid)) ∧
    (z.repeated = 0 ↔ Unique (Pay.assigned x.paid)) ∧
    (z.balance + z.sent = z.due ↔ Unique (Pay.assigned x.paid)) := by
  obtain ⟨_,_,j,_,s,p,u,v⟩ := (reads ..).mp h
  have count := cash x.paid (fun a m => (j.2 a m).2.2.1)
  simp only [← Shares.amount,← count,← s,← p]
  refine ⟨u,v,?_,?_,?_⟩ <;> constructor <;> intro m <;> omega

end Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook
