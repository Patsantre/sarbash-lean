import Dogma.GuaranteeAccordFile
import Dogma.GuaranteeSubject


set_option autoImplicit false
namespace Dogma.Guarantee.Cost
open Guarantee.End.Accord
open Guarantee.Recourse (Allocation credit)
open Guarantee.Ledger (allowed Payment)
open Guarantee.Register (Proper)

structure Pact where
  id : Key
  obligor : Person
  bank : Person
  price : Nat
  term : Allocation

def concluded (x : Case) (p : Pact) (c : Key) :=
  p.id==(text x).id && p.obligor==(text x).parties.principal &&
  p.bank==(text x).parties.guarantor && (text x).object==.money c && admitted x

def ProperFile (x : Case) (p : Pact) (c : Key) :=
  p.id=(text x).id ∧ p.obligor=(text x).parties.principal ∧
  p.bank=(text x).parties.guarantor ∧ (text x).object=.money c ∧ Original x

theorem proper (x p c) : concluded x p c=true ↔ ProperFile x p c := by
  simp [concluded,ProperFile,admission,and_assoc]

def claim (x : Case) (p : Pact) (c : Key) : Option Nat :=
  if concluded x p c then
    some (if credit p.term .statutory p.price then paid x else 0)
  else none

theorem amount (x p c n) : claim x p c=some n ↔
    ProperFile x p c ∧ ((p.term=.insurance ∧ n=0) ∨ (p.term≠.insurance ∧ n=paid x)) := by
  by_cases h : ProperFile x p c
  · cases k : p.term <;> simp [claim,proper,h,k,credit] <;> exact eq_comm
  · simp [claim,proper,h]

theorem price (x p c z) : claim x {p with price:=z} c=claim x p c := by
  cases k : p.term <;> simp [claim,concluded,k,credit]
theorem default (x) (p : Pact) (c) :
    claim x {p with term:=.silent} c=claim x {p with term:=.credit} c := rfl

theorem comparison (x p c) (h : ProperFile x p c) :
    (claim x {p with term:=.silent} c=some (paid x) ∧
     claim x {p with term:=.insurance} c=some 0) ∧
    (claim x {p with term:=.silent} c≠claim x {p with term:=.insurance} c ↔ 0<paid x) := by
  have a : claim x {p with term:=.silent} c=some (paid x) :=
    (amount ..).mpr ⟨h,Or.inr ⟨by simp,rfl⟩⟩
  have b : claim x {p with term:=.insurance} c=some 0 :=
    (amount ..).mpr ⟨h,Or.inl ⟨rfl,rfl⟩⟩
  exact ⟨⟨a,b⟩,by rw [a,b];simp;omega⟩

theorem covered (x p c n) (h : claim x p c=some n) :
    (Unified.covered p.term false (text x).object (paid x)=.amount c n ∧
      p.term≠.insurance) ∨ (p.term=.insurance ∧ n=0) := by
  rcases (amount ..).mp h with ⟨f,u|⟨k,e⟩⟩
  · exact .inr u
  · exact .inl ⟨(Unified.moneyOnly ..).mpr ⟨k,f.2.2.2.1,e.symm⟩,k⟩

theorem explained (x p c n) (h : claim x p c=some n) (e : Item Payment)
    (m : e ∈ money x) (a : allowed (text x) x.cut e=true) :
    e.what.asset=.money c ∧ e.what.guarantor=p.bank ∧
    e.what.beneficiary=(text x).parties.named ∧ e.what.received=true ∧
    ∃ f ∈ x.requests, Proper (text x) x.dispatch.filing x.limit x.cut (money x) f ∧
      f.main.demand=e.what.call ∧ (∃ u, Review.arrived f=some u ∧ (Review.point u).earlier e.time=true) ∧
      ∀ r ∈ x.requests, r.main.demand=e.what.call → r=f := by
  obtain ⟨⟨_,_,b,k,q⟩,_⟩ := (amount ..).mp h
  have w := (Ledger.post_iff (text x) e.what.call x.cut e).mp (by simp [Ledger.applyTo,a])
  obtain ⟨_,sep,all,_,who⟩ := q.2.2.2.2.2.2.1
  obtain ⟨r,mr,u⟩ := who e m a
  obtain ⟨i,t⟩ := (Guarantee.Register.open_iff ..).mp u
  exact ⟨w.2.2.2.1.trans k,w.2.1.trans b.symm,w.2.2.1,w.2.2.2.2.1,r,mr,all r mr,i,t,
    fun s ms v => Guarantee.Register.identity sep ms mr (v.trans i.symm)⟩
end Dogma.Guarantee.Cost
