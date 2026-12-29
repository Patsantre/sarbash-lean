import Dogma.EarnestThreeTests



set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 5500000
namespace Dogma.Earnest.Bargain
open Right (Incident rights Account Due)
def unpaid (x : Case) (k : Key) (b : Incident) (d : Moment) :=
  if k==x.price && b.liable==x.folder.sale.buyer &&
    (priceLeft x b.established d).any (fun z => z.2 && decide (0<z.1)) then
    rights x.folder b b.established d else none

theorem unpaid_iff (x k b d a) :
    unpaid x k b d=some a ↔
      k=x.price ∧ b.liable=x.folder.sale.buyer ∧
      (∃ n, priceLeft x b.established d=some (n,true) ∧ 0<n) ∧
      Due x.folder b b.established d a := by
  rw [←Right.bill]
  cases j : priceLeft x b.established d with
  | none => simp [unpaid,j,Option.any]
  | some w =>
    cases w
    simp [unpaid,j,Option.any,and_assoc]
    split
    · rename_i h
      exact ⟨fun u => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,u⟩,fun u => u.2.2.2.2⟩
    · rename_i h
      exact ⟨by simp,fun u => False.elim (h ⟨u.1,u.2.1,u.2.2.1,u.2.2.2.1⟩)⟩

theorem after {x k b d a} (h : unpaid x k b d=some a) (g : x.offer.clock=.afterDelivery) :
    x.offer.quantity≤received x b.established ∧
    ∃ n, 0<n ∧ n+tender x b.established=x.offer.price ∧
      a.components.retained=tender x b.established := by
  obtain ⟨_,s,⟨n,p,v⟩,q⟩ := (unpaid_iff ..).mp h
  have z := (calculation ..).mp p
  obtain ⟨ob,_,u,_⟩ := Right.parties _ _ _ _ _ ((Right.bill ..).mpr q)
  have w := ((Paper.earnest ..).mp q.2.1).2.1
  obtain ⟨_,_,f,_,_,r,_⟩ := (Earnest.paid _ _ _ _ w).mp rfl
  refine ⟨((byGoods _ _ g).mp z.2.2.2.2.2).2.2.2,n,v,(debt p).1,?_⟩
  rcases u with ⟨_,_,c⟩|⟨m,_,_⟩
  · rw [c]; rfl
  · exact False.elim (r (s.symm.trans (ob.symm.trans (m.trans f))))

namespace Trial
open Right.Example (buyer kept)
def late := {y with log:=[p,{q with time:=⟨9,0⟩}]}
def real := {buyer with established:=d}
theorem limited :
    rights late.folder buyer buyer.established d=some kept ∧
    unpaid late 22 buyer d=none ∧
    unpaid late 22 {real with established:=⟨9,0⟩} d=none ∧
    unpaid late 22 real d=some kept ∧ unpaid late 21 real d=none ∧
    unpaid part 22 real d=none ∧ unpaid deadline 22 buyer d=some kept := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Earnest.Bargain
