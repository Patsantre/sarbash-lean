import Dogma.TeamReimburse
import Dogma.TeamAllocationAll
set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.Refund
open Allocation (Sheet rows)

theorem paidWhole (c : Case) (force : Option Form) (b : Sheet) (e : Line)
    (a : Edition.Current c.form c.signatures c.due force) (j : read c.form=some .all)
    (f : Fair c.form c.signatures c.due c.cut .all c.bank)
    (one : receipts c.bank c.cut=[e])
    (fullPayment : e.what.delivery.units=c.form.header.debt.units)
    (table : rows b e=c.form.parts)
    (who : c.payer ∈ c.form.header.members) (gave : e.what.delivery.giver=c.payer)
    (inTime : e.time.through c.settled=true) (cut : c.settled.through c.cut=true) :
    funded c (.allocated force b)=true := by
  apply (funds_iff ..).mpr
  refine ⟨j,who,cut,?_,?_⟩
  · exact Allocation.oneReceipt a j f one fullPayment table (by simp)
      (fun i h => by simp at h;rw [h];exact List.mem_cons_of_mem _ who)
  · rw [one];simp [inTime,gave]

theorem actual {c m i k r d} (h : portion c m i=some (k,r,d)) :
    total (fun _ => true) (receipts c.bank c.cut)=c.form.header.debt.units ∧
    (∀ e ∈ receipts c.bank c.cut,
      e.what.delivery.giver=c.payer ∧ e.what.delivery.recipient=c.form.header.debt.creditor ∧
      e.time.through c.settled=true) ∧
    ∀ e ∈ receipts c.returns c.cut,
      Later c e ∧ ∀ y ∈ receipts c.bank c.cut, e.uid≠y.uid := by
  obtain ⟨a,_⟩ := (allocation ..).mp h
  obtain ⟨_,_,_,p,t⟩ := (funds_iff ..).mp a.1
  have own (e) (z : e ∈ receipts c.bank c.cut) :
      e.what.delivery.recipient=c.form.header.debt.creditor := by
    obtain ⟨x,y⟩ := List.mem_filter.mp z
    obtain ⟨l,w⟩ := List.mem_filter.mp x
    cases m with
    | legacy =>
      obtain ⟨_,_,b,_⟩ := (result ..).mp p
      exact (b.2.2.2.2 e l w y).2.2.2.1
    | allocated force b =>
      obtain ⟨_,_,⟨_,f,_⟩,_⟩ := (Allocation.result ..).mp p
      exact (f.2.2.2.2 e l w y).2.2.2.1
  have backPaid := (movement c).mp a.2.1
  exact ⟨credited _ _ a.1,fun e z => ⟨(t e z).2,own e z,(t e z).1⟩,
    fun e z => ⟨backPaid.2.2.2 e z,fun _ y =>
      backPaid.2.1 e (List.mem_filter.mp z).1 _ (List.mem_filter.mp y).1⟩⟩

theorem sameAccount (c : Case) (force : Option Form)
    (a : Edition.Current c.form c.signatures c.due force) (i) :
    portion c (.allocated force Allocation.single) i=portionOf c i := by
  simp only [portionOf,portion,approved,funded,credit,Allocation.unchanged _ _ _ _ _ _ _ a]

end Dogma.Personal.Team.Book.Account.Refund
