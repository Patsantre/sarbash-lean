import Dogma.LotAccumulated
set_option autoImplicit false
namespace Dogma.Amount.PieceOrder.Repeat.Bands.Cumulative
open Components MixedPayment
inductive Reason where
  | aggregate (d : Signed)
  | prior (basis : LegalBasis)
  deriving Repr, DecidableEq

def read (f : Data) (d : Signed) (e : Evidence) : Option (Reason × Journal) :=
  if clear f d then
    match e with
    | .yes => some (.aggregate d,calculate d 0 f.debt.parts f.payments)
    | .no => (ordinary f .silent).map (fun p => (.prior p.1,p.2))
    | _ => none
  else none

theorem effective (f d b j) : read f d .yes=some (b,j) ↔
    Valid f d ∧ b=.aggregate d ∧ Book d 0 f.debt.parts f.payments j := by
  by_cases h : Valid f d
  · have ok : Budget d f.debt.parts := by
      intro n
      rw [covers h]
      exact (within_iff ..).mpr (fun _ => Nat.le_refl _)
    have same : total d.what.small=f.debt.parts := h.2.1.2.2.2.2.2.2.1
    have v : gross f.payments ≤ f.debt.parts.total := by
      rw [←same,sumAll]
      exact Nat.le_of_lt (eligible h.2.1 h.2.2.2).1
    rw [book_iff _ _ _ _ _ ok]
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

theorem onPrefix (f d b j) (h : read f d .yes=some (b,j))
    (p es : List (Item Delivery)) (e : Item Delivery) (w : f.payments=p++e::es) :
    ∃ s, Posted j p.length e.uid
      (allocation (order d (gross p + e.what.units)) s e.what.units) := by
  obtain ⟨v,_,g⟩ := (effective ..).mp h
  have bud : Budget d f.debt.parts := by
    intro n
    rw [covers v]
    exact (within_iff ..).mpr (fun _ => Nat.le_refl _)
  rw [←(g.invert bud).2,w]
  simpa using firstAfter d 0 p es e f.debt.parts

theorem firstOnly (f : Data) (d : Signed) (e : Item Delivery) (h : f.payments=[e]) :
    (read f d .yes).map Prod.snd = (Bands.read f d .yes).map Prod.snd := by
  cases c : clear f d <;> simp [Bands.read,read,c,h,calculate,Bands.calculate]

end Dogma.Amount.PieceOrder.Repeat.Bands.Cumulative
