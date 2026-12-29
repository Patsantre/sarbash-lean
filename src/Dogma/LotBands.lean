import Dogma.LotWording



set_option autoImplicit false
namespace Dogma.Amount.PieceOrder.Repeat.Bands
open Components MixedPayment

def before (t : Pact.Term) :=
  Pact.all.any fun s => t.precedes.all fun p =>
    decide (Pact.position s p.1 < Pact.position s p.2)

theorem strict (t) : before t=true ↔
    ∃ s, ∀ p ∈ t.precedes, Pact.position s p.1 < Pact.position s p.2 := by
  simp [before,List.any_eq_true,List.all_eq_true,Pact.complete]

theorem noLoop {t : Pact.Term} {i} (m : (i,i) ∈ t.precedes) : before t=false := by
  rw [← Bool.not_eq_true]
  intro h
  obtain ⟨s,r⟩ := (strict ..).mp h
  exact (Nat.lt_irrefl _) (r (i,i) m)

def checked (f : Data) (d : Sheet) (e : Evidence) :=
  if e==.yes && !before d.what.clause.term then none else interpret f d e

theorem compatibility (f) (d : Sheet) (e) (h : before d.what.clause.term=true) :
    checked f d e=interpret f d e := by simp [checked,h]

theorem blocked (f) (d : Sheet) (i) (m : (i,i) ∈ d.what.clause.term.precedes) :
    checked f d .yes=none := by simp [checked,noLoop m]

structure Clause where
  terms : Pact.Term
  partialPayments : Bool
  ceiling : Nat
  small : List Lot
  large : List Lot
  deriving DecidableEq, Repr
abbrev Signed := Item Clause

def clause (d : Signed) (xs : List Lot) : Document :=
  ⟨d.uid,d.deal,d.time,⟨d.what.terms,d.what.partialPayments,xs⟩⟩

def order (d : Signed) (n : Nat) :=
  if n ≤ d.what.ceiling then d.what.small else d.what.large

def clear (f : Data) (d : Signed) :=
  before d.what.terms && agrees f (clause d d.what.small) &&
    agrees f (clause d d.what.large) && admissible (f.old .silent)

def Valid (f : Data) (d : Signed) :=
  (∃ s, ∀ p ∈ d.what.terms.precedes, Pact.position s p.1 < Pact.position s p.2) ∧
    Agreement f (clause d d.what.small) ∧ Agreement f (clause d d.what.large) ∧
    Actual (f.old .silent)

theorem valid (f d) : clear f d=true ↔ Valid f d := by
  simp only [clear,Bool.and_eq_true,strict,agreement_iff,admissible_iff,Valid,and_assoc]

theorem covers {f d} (h : Valid f d) (n : Nat) :
    total (order d n)=f.debt.parts := by
  unfold order
  split
  · exact h.2.1.2.2.2.2.2.2.1
  · exact h.2.2.1.2.2.2.2.2.2.1
end Dogma.Amount.PieceOrder.Repeat.Bands
