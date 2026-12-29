import Dogma.LotBandBook
set_option autoImplicit false
namespace Dogma.Amount.PieceOrder.Repeat.Bands
open Components MixedPayment
inductive Reason where
  | band (d : Signed)
  | prior (basis : LegalBasis)
  deriving Repr, DecidableEq

def read (f : Data) (d : Signed) (e : Evidence) : Option (Reason × Journal) :=
  if clear f d then
    match e with
    | .yes => some (.band d,calculate d f.debt.parts f.payments)
    | .no => (ordinary f .silent).map (fun p => (.prior p.1,p.2))
    | _ => none
  else none

theorem effective (f d b j) : read f d .yes=some (b,j) ↔
    Valid f d ∧ b=.band d ∧ Book d f.debt.parts f.payments j := by
  by_cases h : Valid f d
  · have ok : Budget d f.debt.parts := by
      intro n
      rw [covers h]
      exact (within_iff ..).mpr (fun _ => Nat.le_refl _)
    have same : total d.what.small=f.debt.parts := h.2.1.2.2.2.2.2.2.1
    have v : gross f.payments ≤ f.debt.parts.total := by
      rw [←same,sumAll]
      exact Nat.le_of_lt (eligible h.2.1 h.2.2.2).1
    rw [book_iff _ _ _ _ ok]
    simp [read,valid,h,v,eq_comm (a:=b),eq_comm (a:=j)]
  · simp [read,valid,h]

theorem unresolved (f d) :
    read f d .unknown=none ∧ read f d .conflict=none := by simp [read]

theorem fallback {f d} (h : Valid f d) :
    read f d .no=(ordinary f .silent).map (fun p => (Reason.prior p.1,p.2)) := by
  simp [read,valid,h]

theorem outstanding {f : Data} {d : Signed} {b j}
    (h : read f d .yes=some (b,j)) :
    ∃ z, j.remaining=some z ∧ z.total+gross f.payments=f.bond.units ∧ Within z f.debt.parts := by
  obtain ⟨⟨_,_,_,v⟩,_,k⟩ := (effective ..).mp h
  obtain ⟨z,m,q,w⟩ := k.balance
  exact ⟨z,m,q.trans v.size,w⟩

theorem each {f : Data} {d : Signed} {b j}
    (h : read f d .yes=some (b,j)) (e) (m : e ∈ f.payments) :
    ∃ n z, Posted j n e.uid z ∧ z.total=e.what.units ∧
      (∀ k y, Posted j k e.uid y → n=k ∧ z=y) ∧
      ∀ u, u<e.what.units ↔ ∃ l, Assigned z u l := by
  obtain ⟨⟨_,_,_,v⟩,_,k⟩ := (effective ..).mp h
  obtain ⟨n,z,w,u⟩ := k.present e m
  exact ⟨n,z,w,u,fun _ _ => k.once v.1 w,fun a => by rw [assigned_iff,u]⟩
end Dogma.Amount.PieceOrder.Repeat.Bands
