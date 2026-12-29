import Dogma.PledgeAccounting
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Damage



def earlierAmount (i : Input) (a b : Nat) :=
  {i with facts:={i.facts with old:={i.facts.old with aheadOfSurety:=a},
                                 now:={i.facts.now with aheadOfSurety:=b}}}

theorem independent (w l i v a b) :
    compare w l (earlierAmount i a b) v=compare w l i v := by
  obtain ⟨d,o,f,p,q,⟨_,_,_,_,_,_,_,_,_,_,_,_,ev,_,_,_,_,_⟩⟩ := i
  cases ev <;> rfl

def redistribute (v : Test) (z : Result) (i : Input) (x : Sale × Sale) :=
  (distribute v z i.facts.old.netSaleProceeds x.1.interest,
   distribute v z i.facts.now.netSaleProceeds x.2.interest)

theorem change (w i u v z r s) (t : Paired w i u z r s) :
    let p := redistribute v z i (r,s)
    Paired w i v z p.1 p.2 := by
  obtain ⟨a,b,c,d,e,f,_,h,_,m⟩ := t
  exact ⟨a,b,c,d,e,f,(distribution ..).mp rfl,h,(distribution ..).mp rfl,m⟩

theorem fixedAmounts (w i v z r s) (t : Paired w i v z r s) :
    redistribute v z i (r,s)=(r,s) := by
  obtain ⟨_,_,_,_,_,_,a,_,b,_⟩ := t
  exact Prod.ext ((distribution ..).mpr a) ((distribution ..).mpr b)

theorem sameInterests (w i u v r s) :
    (∃ x y, (x,y) ∈ pairs w i u ∧ x.interest=r ∧ y.interest=s) ↔
    (∃ x y, (x,y) ∈ pairs w i v ∧ x.interest=r ∧ y.interest=s) := by
  constructor
  · rintro ⟨x,y,h,rfl,rfl⟩
    obtain ⟨z,e⟩ := (pairs_iff ..).mp h
    exact ⟨_,_,(pairs_iff ..).mpr ⟨z,change _ _ _ v _ _ _ e⟩,rfl,rfl⟩
  · rintro ⟨x,y,h,rfl,rfl⟩
    obtain ⟨z,e⟩ := (pairs_iff ..).mp h
    exact ⟨_,_,(pairs_iff ..).mpr ⟨z,change _ _ _ u _ _ _ e⟩,rfl,rfl⟩

def readings (w : From) (l : Lost.Reading) (i : Input) :=
  (compare w l i .allClaims).bind fun a =>
    ((compare w l i .securedOnly).filter fun b =>
       a.before.interest==b.before.interest && a.after.interest==b.after.interest).map
      fun b => (a,b)

theorem readings_iff (w l i a b) :
    (a,b) ∈ readings w l i ↔
      a ∈ compare w l i .allClaims ∧ b ∈ compare w l i .securedOnly ∧
      a.before.interest=b.before.interest ∧ a.after.interest=b.after.interest := by
  simp only [readings,Joint.collect,List.mem_map,List.mem_filter,Prod.mk.injEq,
    Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨a,h,b,⟨k,t⟩,rfl,rfl⟩;exact ⟨h,k,t⟩
  · rintro ⟨h,k,t⟩;exact ⟨a,h,b,⟨k,t⟩,rfl,rfl⟩

theorem left (w l i a) :
    (∃ b, (a,b) ∈ readings w l i) ↔ a ∈ compare w l i .allClaims := by
  constructor
  · rintro ⟨b,h⟩;exact ((readings_iff ..).mp h).1
  intro h
  obtain ⟨⟨z,t⟩,_⟩ := (compare_iff ..).mp h
  have p := change _ _ _ .securedOnly _ _ _ t
  have m := (pairs_iff ..).mpr ⟨z,p⟩
  exact ⟨_,(readings_iff ..).mpr ⟨h,List.mem_map.mpr ⟨_,m,rfl⟩,rfl,rfl⟩⟩

theorem right (w l i b) :
    (∃ a, (a,b) ∈ readings w l i) ↔ b ∈ compare w l i .securedOnly := by
  constructor
  · rintro ⟨a,h⟩;exact ((readings_iff ..).mp h).2.1
  intro h
  obtain ⟨⟨z,t⟩,_⟩ := (compare_iff ..).mp h
  have p := change _ _ _ .allClaims _ _ _ t
  have m := (pairs_iff ..).mpr ⟨z,p⟩
  exact ⟨_,(readings_iff ..).mpr ⟨List.mem_map.mpr ⟨_,m,rfl⟩,h,rfl,rfl⟩⟩
end Dogma.Personal.Transfer.Collateral.Damage
