import Dogma.BillContinuation
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Dogma.Interest.Bonds.More
open Components

theorem discharge (p s k y)
    (a : atClose p.model.order (account p s k) k.last=some y) :
    y.costs=0 ∧ y.late=0 ∧ y.capital≤s.capital ∧ y.charge≤s.balance ∧
    y.capital+y.charge+received p s k =
      s.capital+s.balance+(received p s k-(s.capital+s.balance)) := by
  obtain ⟨_,_,_,_,_,g,r,x,_,c,⟨w,h,_⟩,rfl⟩ := (Amount.credit_iff ..).mp a
  have eq : received p s k=r := (received_iff ..).mpr c
  rw [eq]
  simp only [account,Amount.Debt.parts,Amount.Within,Amount.rest,Parts.total] at w h ⊢
  omega

theorem step (p curve s k u) (h : close p curve s k=some u) :
    u.day=k.last ∧ s.day<u.day ∧ u.history=s.history++k.payments ∧
    Trace.Admissible u.history ∧ u.capital≤s.capital ∧
    s.accrued≤u.accrued ∧ u.balance≤s.balance+(u.accrued-s.accrued) ∧
    u.tendered=s.tendered+received p s k ∧
    u.excess=s.excess+(received p s k-(s.capital+s.balance)) ∧
    u.capital+u.balance+u.tendered+s.accrued+s.excess =
      s.capital+s.balance+s.tendered+u.accrued+u.excess := by
  obtain ⟨⟨v,t,_⟩,y,_,n,a,_,_,rfl⟩ := (closes ..).mp h
  obtain ⟨_,_,b,c,d⟩ := discharge _ _ _ _ a
  refine ⟨rfl,v,rfl,t,b,?_,?_,rfl,rfl,?_⟩ <;> simp only [append] <;> omega



theorem unchanged (p curve s k u) (h : close p curve s k=some u)
    (z : received p s k=0) :
    u.capital=s.capital ∧ u.balance=s.balance+(u.accrued-s.accrued) := by
  obtain ⟨_,_,_,_,a,b,c,d,e,g⟩ := step _ _ _ _ _ h
  omega

theorem capitalOnly (p s k d v)
    (a : outstanding p.model.order (account p s k) d=some v) :
    v≤s.capital := by
  cases t : atClose p.model.order (account p s k) d with
  | none => simp [outstanding,t] at a
  | some y =>
    simp [outstanding,t] at a
    subst v
    obtain ⟨_,_,_,_,_,_,_,x,_,_,_,rfl⟩ := (Amount.credit_iff ..).mp t
    exact Nat.sub_le _ _

end Dogma.Interest.Bonds.More
