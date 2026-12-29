import Dogma.LotByLot
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Amount.PieceOrder.Repeat
open Components MixedPayment

inductive Interval where | series | payment deriving DecidableEq, Repr
structure Wording where
  clause : PieceOrder.Clause
  interval : Interval
  deriving DecidableEq, Repr
abbrev Sheet := Item Wording

def main (d : Sheet) : Document :=
  ⟨d.uid,d.deal,d.time,d.what.clause⟩

inductive Source where
  | earlier (b : LegalBasis)
  | renewed (id : Key) (xs : List Lot)
  deriving DecidableEq, Repr

def prior (w : Option (LegalBasis × Journal)) :=
  w.map fun p => (Source.earlier p.1,p.2)



def interpret (f : Data) (d : Sheet) (e : Evidence) :=
  let a := main d
  match d.what.interval,e with
  | .payment,.yes =>
    if agrees f a && admissible (f.old .silent) then
      some (Source.renewed d.uid d.what.clause.lots,
        calculate d.what.clause.lots f.debt.parts f.payments)
    else none
  | _,_ => prior (PieceOrder.evaluate f (.parts a e))

theorem previous (f) (d : Sheet) (e : Evidence) (old : d.what.interval=.series ∨ e≠.yes) :
    interpret f d e=prior (PieceOrder.evaluate f (.parts (main d) e)) := by
  cases i : d.what.interval <;> cases e <;> simp_all [interpret]

theorem fallback (f d) (u : Agreement f (main d)) (v : Actual (f.old .silent)) :
    interpret f d .no=prior (ordinary f .silent) := by
  rw [previous f d .no (Or.inr (by decide)),ineffective f _ u v]

theorem openTerm (f d) :
    interpret f d .unknown=none ∧ interpret f d .conflict=none := by
  simp [previous f d .unknown (Or.inr (by decide)),previous f d .conflict (Or.inr (by decide)),
    (unresolved f (main d)).1,(unresolved f (main d)).2,prior]

theorem renewed_iff (f : Data) (d : Sheet) (b j) (i : d.what.interval=.payment) :
    interpret f d .yes=some (b,j) ↔
      Agreement f (main d) ∧ Actual (f.old .silent) ∧
      b=.renewed d.uid d.what.clause.lots ∧
      Book d.what.clause.lots f.debt.parts f.payments j := by
  have ok : (agrees f (main d) && admissible (f.old .silent))=true ↔
      Agreement f (main d) ∧ Actual (f.old .silent) := by
    simp [agreement_iff,admissible_iff]
  simp only [interpret,i]
  by_cases h : Agreement f (main d) ∧ Actual (f.old .silent)
  · have same : total d.what.clause.lots=f.debt.parts := h.1.2.2.2.2.2.2.1
    have w : Within f.debt.parts (total d.what.clause.lots) := by
      rw [same]
      exact (within_iff ..).mpr (fun _ => Nat.le_refl _)
    have z : gross f.payments ≤ f.debt.parts.total := by
      rw [←same,sumAll]
      exact Nat.le_of_lt (eligible h.1 h.2).1
    rw [if_pos (ok.mpr h),book_iff _ _ _ _ w]
    simp [h.1,h.2,z,eq_comm (a:=b),eq_comm (a:=j)]
  · rw [if_neg (fun a => h (ok.mp a))]
    constructor
    · intro k; contradiction
    · rintro ⟨a,m,_⟩
      exact False.elim (h ⟨a,m⟩)

theorem single (xs e) : calculate xs (total xs) [e]=write xs 0 [e] := by
  have z : ∀ t, sub t zero=t := fun t => by apply byLine;intro i;simp
  simp [calculate,allocation,remainder,write,leaves,first,debit,blank,z]

theorem outstanding {f : Data} {d : Sheet} {b j} (i : d.what.interval=.payment)
    (h : interpret f d .yes=some (b,j)) :
    ∃ z, j.remaining=some z ∧ z.total+gross f.payments=f.bond.units ∧ Within z f.debt.parts := by
  obtain ⟨_,v,_,k⟩ := (renewed_iff _ _ _ _ i).mp h
  obtain ⟨z,m,q,w⟩ := k.balance
  exact ⟨z,m,q.trans v.size,w⟩

theorem each {f : Data} {d : Sheet} {b j} (i : d.what.interval=.payment)
    (h : interpret f d .yes=some (b,j)) (e) (m : e ∈ f.payments) :
    ∃ n z, Posted j n e.uid z ∧ z.total=e.what.units ∧
      (∀ k y, Posted j k e.uid y → n=k ∧ z=y) ∧
      ∀ u, u<e.what.units ↔ ∃ l, Assigned z u l := by
  obtain ⟨_,v,_,k⟩ := (renewed_iff _ _ _ _ i).mp h
  obtain ⟨n,z,w,u⟩ := k.present e m
  exact ⟨n,z,w,u,fun _ _ => k.once v.1 w,fun a => by rw [assigned_iff,u]⟩
end Dogma.Amount.PieceOrder.Repeat
