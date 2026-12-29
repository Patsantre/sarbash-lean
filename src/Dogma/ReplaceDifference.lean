import Dogma.ReplaceFreight
set_option autoImplicit false
namespace Dogma.Injury.Replace.Units

theorem coveredValue (f r d qs a z)
    (m : z ∈ select f r (.agreed d) qs a)
    (complete : d.qty=f.original.duty.units-credit f) :
    z.replaced=d.qty ∧ z.indexed=0 ∧ z.uncovered=0 ∧
      z.additional=d.qty*(d.each-f.original.each) ∧ (0<z.additional ↔ f.original.each<d.each) := by
  obtain ⟨_,_,_,_,_,_,q,c,i,k⟩ := (selected ..).mp m
  rcases (covers ..).mp i with ⟨t,_⟩ | ⟨u,e,_,_,b,l,h⟩
  · contradiction
  cases e
  have pos : 0<d.qty := ((concrete ..).mp b).2.2.2.2.2.2.1
  subst q;subst c
  have eq : d.qty=(rest f).duty.units := complete
  have no : useMarket r (rest f) d.qty=false := by simp [useMarket,eq]
  have result : z=calculate r (rest f) d.qty (d.qty*d.each) none :=
    (k.resolve_right (fun x => by rw [no] at x;cases x.1)).2
  subst z
  refine ⟨rfl,rfl,by simp [calculate,eq],?_,?_⟩
  · simp [calculate,gap,Nat.mul_sub_left_distrib,rest]
  · change 0<d.qty*d.each+0-d.qty*f.original.each ↔ f.original.each<d.each
    rw [Nat.add_zero,←Nat.mul_sub_left_distrib]
    constructor
    · intro p
      by_cases k : f.original.each<d.each
      · exact k
      rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_lt k),Nat.mul_zero] at p
      contradiction
    · exact fun g => Nat.mul_pos pos (Nat.sub_pos_of_lt g)

theorem spotValue (f r qs a z i) (m : z ∈ select f r .absent qs a) (p : z.via=some i) :
    z.additional=(f.original.duty.units-credit f)*(i.price+i.costs-f.original.each) := by
  obtain ⟨_,_,q,k⟩ := alone _ _ _ _ _ _ m p
  rw [k,q]
  simp only [gap,Nat.mul_sub_left_distrib,Nat.mul_add]

theorem sameValue (f r d qs a z w i)
    (m : z ∈ select f r (.agreed d) qs a)
    (complete : d.qty=f.original.duty.units-credit f)
    (p : w ∈ select f r .absent qs a) (u : w.via=some i) (h : d.each=i.price+i.costs) :
    z.additional=w.additional := by
  rw [(coveredValue _ _ _ _ _ _ m complete).2.2.2.1,spotValue _ _ _ _ _ _ p u,h,complete]

theorem seller (a b : Nat) :
    gap .buyer a b 0 + gap .seller a b 0=gap .distance a b 0 ∧
      (gap .buyer a b 0=0 ∨ gap .seller a b 0=0) := by
  simp [gap];omega
end Dogma.Injury.Replace.Units
