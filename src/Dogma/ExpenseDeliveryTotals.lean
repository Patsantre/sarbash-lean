import Dogma.ExpenseDeliveryCheck
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook.Extras
open EventKeys (Unique)

theorem distinctLines (v r x ps b) (h : Proven v r x ps) :
    ∀ d ∈ parts r x b, Unique d.pieces := by
  intro d hd
  rcases (part_iff ..).mp hd with ⟨_,i,hi,c,hc,k,rfl⟩|⟨_,a,m,rfl⟩
  · exact (h.2.2.2 _ ((File.expenses_iff ..).mpr ⟨i,hi,c,hc,k,rfl⟩)).2.2.2.2.1
  exact (h.2.2.1.1.2.2.2.2 a m).2.2.1

theorem sumAll (v r x ps b) (h : Proven v r x ps) :
    (Shares.all (parts r x b)).length = gross r x b := by
  have a := lengths (x.expenses r.view) material
    (fun i => Billing.net r.view i.cost x.assessed) (fun i m => (h.2.2.2 i m).2.2.2.2.2.1)
  have c := lengths (x.others r.labor) harm (fun i => i.loss.units)
    (fun i m => (h.2.2.1.1.2.2.2.2 i m).2.2.2)
  rw [parts,size,gross]
  cases b <;> cases q : r.basis <;> simp only [q,if_true,if_false,Bool.false_eq_true,a,c]
    <;> simp [a,c] <;> rfl

theorem addition (v r x ps b z) (h : (b,z) ∈ read v r x ps) :
    z.due ≤ gross r x b ∧ (z.due = gross r x b ↔ Apart (parts r x b)) ∧
    (z.due < gross r x b ↔ ¬ Apart (parts r x b)) := by
  obtain ⟨k,_,_,a⟩ := (reads ..).mp h
  have q := Shares.capped (Shares.all (parts r x b))
  rw [← sumAll v r x ps b k,a.1,Shares.covered, Shares.amount,
    separate _ (distinctLines _ _ _ _ _ k)]
  refine ⟨q,Iff.rfl,?_⟩
  rw [← separate _ (distinctLines v r x ps b k),← Shares.amount]
  omega

theorem allocation (v r x ps b z) (h : (b,z) ∈ read v r x ps) :
    z.balance + z.applied = z.due ∧ z.applied + z.repeated = z.sent ∧
    (z.applied = z.sent ↔ Unique (Pay.assigned x.paid)) ∧
    (z.repeated = 0 ↔ Unique (Pay.assigned x.paid)) ∧
    (z.balance + z.sent = z.due ↔ Unique (Pay.assigned x.paid)) := by
  obtain ⟨_,_,j,_,s,p,u,v⟩ := (reads ..).mp h
  have count := cash x.paid (fun a m => (j.2 a m).2.2.1)
  simp only [← Shares.amount,← count,← s,← p]
  refine ⟨u,v,?_,?_,?_⟩ <;> constructor <;> intro m <;> omega

end Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook.Extras
