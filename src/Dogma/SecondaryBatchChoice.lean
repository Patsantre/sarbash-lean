import Dogma.SecondaryBatchPay


set_option autoImplicit false
namespace Dogma.Secondary.Triangle.Batch

def resized (p : Payment) (n : Nat) : Payment :=
  {p with actual:={p.actual with what:={p.actual.what with units:=n}}}

theorem resizedProper {p : Payment} (h : Proper p) {n : Nat} (k : 0<n) :
    Proper (resized p n) := by
  obtain ⟨a,b,c,g,e,f,l,t⟩ := h
  obtain ⟨q,r,⟨j,s,m,_⟩,o⟩ := (Warning.paid_iff ..).mp b
  exact ⟨a,(Warning.paid_iff ..).mpr ⟨q,r,⟨j,s,m,k⟩,o⟩,c,g,e,f,l,t⟩

theorem onlySize {p a d w z f} (h : checkPay p a d w=some (z,f)) {n : Nat} (k : 0<n) :
    ∃ y,checkPay (resized p n) a d w=some (z,y) ∧ y.paid=n ∧
    y.external=z.adjusted-n ∧ y.extra=n-z.adjusted := by
  obtain ⟨b,t,m⟩ := (settled ..).mp h
  obtain ⟨q,u,r,y,x,_⟩ := (closed ..).mp m
  let v := resized p n
  have g : checkPay v a d w=some (z,compute v r d.lower) :=
    (settled ..).mpr ⟨b,t,(closed ..).mpr ⟨resizedProper q k,u,r,y,x,rfl⟩⟩
  obtain ⟨_,_,_,_,l,o,_⟩ := matched g
  exact ⟨_,g,rfl,l,o⟩

theorem prevent {p a d w z f} (h : checkPay p a d w=some (z,f)) (k : 0<z.original) :
    z.adjusted<z.original ∧
      (z.adjusted=0 ∨ ∃ y,checkPay (resized p z.adjusted) a d w=some (z,y) ∧
        y.paid=z.adjusted ∧ y.external=0 ∧ y.extra=0) := by
  refine ⟨(less ((settled ..).mp h).1).2.2.2.2.2.1 k,?_⟩
  by_cases e : z.adjusted=0
  · exact Or.inl e
  obtain ⟨y,g,m,q,r⟩ := onlySize h (Nat.pos_of_ne_zero e)
  exact Or.inr ⟨y,g,m,by omega,by omega⟩

end Dogma.Secondary.Triangle.Batch
