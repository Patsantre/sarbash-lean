import Dogma.PartialDates


set_option autoImplicit false
namespace Dogma.Injury.Price.Partial
def unitPrices (f : File) (p : Nat) :=
  rates ⟨.redress,p,f.receipt.time.day⟩ f.need f.seen (observed f)

theorem paidAt (f n x y) (h : (n,x,y) ∈ options f) :
    ∃ r ∈ unitPrices f x.1.place, 0<r ∧ n*r=f.receipt.what.units ∧
    ∀ k ∈ unitPrices f x.1.place, k=r := by
  obtain ⟨_,_,e,d,_⟩ := dates _ _ _ _ h
  obtain ⟨_,_,_,r,q,p,c,_⟩ := sum _ _ _ _ h
  have u := ((split_at ..).mp ((collected ..).mp h).2.1).2.2.2.1
  rcases x with ⟨⟨j,i,g⟩,s⟩
  simp only at e d q
  subst j g s
  obtain ⟨_,_,_,a,b,_⟩ := (priced ..).mp u
  exact ⟨r,a,p,c,b⟩

theorem comparable (f g n m x y z w) (h : (n,x,y) ∈ options f)
    (k : (m,z,w) ∈ options g) (doc : f.link=g.link) (place : x.1.place=z.1.place) :
    n=m ↔ ∃ r ∈ unitPrices f x.1.place, r ∈ unitPrices g x.1.place := by
  obtain ⟨r,u,a,b,c⟩ := paidAt _ _ _ _ h
  obtain ⟨s,v,_,j,d⟩ := paidAt _ _ _ _ k
  have cash : f.receipt=g.receipt :=
    ((original _ _ _ _ h).2.2.2.2.symm.trans (congrArg Identification.receipt doc)).trans
      (original _ _ _ _ k).2.2.2.2
  rw [←place] at v d
  rw [cash] at b
  constructor
  · intro eq
    subst m
    have same := Nat.eq_of_mul_eq_mul_left (sum _ _ _ _ h).1 (b.trans j.symm)
    exact ⟨r,u,same.symm ▸ v⟩
  rintro ⟨p,t,i⟩
  have same := (d _ i).symm.trans (c _ t)
  rw [same] at j
  exact Nat.eq_of_mul_eq_mul_right a (b.trans j.symm)

theorem identical (f g n m x y z w) (h : (n,x,y) ∈ options f)
    (k : (m,z,w) ∈ options g) (doc : f.link=g.link) (place : x.1.place=z.1.place)
    (q : f.quotes=g.quotes) (t : f.seen=g.seen) : n=m := by
  have title := original _ _ _ _ h
  have other := original _ _ _ _ k
  have a := (title.2.2.2.1.symm.trans (congrArg Identification.need doc)).trans other.2.2.2.1
  have b := (title.2.2.2.2.symm.trans (congrArg Identification.receipt doc)).trans other.2.2.2.2
  have e : unitPrices f x.1.place=unitPrices g x.1.place := by
    unfold unitPrices observed
    rw [a,b,q,t]
  obtain ⟨r,u,_⟩ := paidAt _ _ _ _ h
  exact (comparable _ _ _ _ _ _ _ _ h k doc place).mpr ⟨r,u,e ▸ u⟩
end Dogma.Injury.Price.Partial
