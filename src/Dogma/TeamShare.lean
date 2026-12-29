import Dogma.Cosurety
set_option autoImplicit false
namespace Dogma.Personal.Team



def portion (x y a b : Nat) :=
  let k := (x+y)*a/(a+b)
  if k≤x+y ∧ 0<a+b ∧ k*(a+b)=(x+y)*a then some k else none

theorem portion_iff (x y a b k : Nat) : portion x y a b=some k ↔
    k ∈ quota x y a b := by
  rw [quota_iff]
  constructor
  · unfold portion
    dsimp only
    split
    · intro e; cases e; assumption
    · intro e; cases e
  · intro h
    have same : (x+y)*a/(a+b)=k := by
      rw [←h.2.2,Nat.mul_div_cancel _ h.2.1]
    simp [portion,same,h]

def weighted (joint : Bool) (external x y a b received reverse : Nat) :=
  (portion x y a b).bind (fun k => settle joint external x y k received reverse)

theorem weighted_iff (j d x y a b p q z) : weighted j d x y a b p q=some z ↔
    j=true ∧ d=0 ∧ ∃ k, k ∈ quota x y a b ∧ z.toFirst+p=x-k ∧ z.toSecond+q=k-x := by
  simp only [weighted,Option.bind_eq_some,portion_iff,division]
  constructor
  · rintro ⟨k,f,g,u,_,t⟩; exact ⟨g,u,k,f,t⟩
  · rintro ⟨g,u,k,f,t⟩; exact ⟨k,f,g,u,((quota_iff ..).mp f).1,t⟩

theorem singlePayer (j d x a b p q z) : weighted j d x 0 a b p q=some z ↔
    j=true ∧ d=0 ∧ 0<a+b ∧ z.toSecond=0 ∧ q=0 ∧
    z.toFirst+p ≤ x ∧ (z.toFirst+p)*(a+b)=x*b := by
  simp only [weighted_iff,Nat.add_zero,quota_iff]
  have mul : x*(a+b)=x*a+x*b := Nat.mul_add x a b
  constructor
  · rintro ⟨r,s,k,⟨low,nonzero,prop⟩,f,g⟩
    have eq : k+(z.toFirst+p)=x := by omega
    have sum := congrArg (fun n => n*(a+b)) eq
    dsimp only at sum
    rw [Nat.add_mul] at sum
    exact ⟨r,s,nonzero,by omega,by omega,by omega,by omega⟩
  · rintro ⟨r,s,nonzero,h,q0,l,m⟩
    have eq : x-(z.toFirst+p)+(z.toFirst+p)=x := by omega
    have sum := congrArg (fun n => n*(a+b)) eq
    dsimp only at sum
    rw [Nat.add_mul] at sum
    exact ⟨r,s,x-(z.toFirst+p),⟨by omega,nonzero,by omega⟩,by omega,by omega⟩

theorem mirrorQuota (x y a b k : Nat) (h : k ∈ quota x y a b) :
    x+y-k ∈ quota y x b a := by
  rw [quota_iff] at *
  have eq : x+y-k+k=x+y := by omega
  have equality := congrArg (fun n => n*(a+b)) eq
  dsimp only at equality
  rw [Nat.add_mul,Nat.mul_add (x+y)] at equality
  rw [Nat.add_comm y x,Nat.add_comm b a]
  omega

def reverseSides (z : Balance) : Balance := ⟨z.toSecond,z.toFirst⟩

theorem mirror (j d x y a b p q z) (h : weighted j d x y a b p q=some z) :
    weighted j d y x b a q p=some (reverseSides z) := by
  obtain ⟨u,w,k,g,f,o⟩ := (weighted_iff ..).mp h
  refine (weighted_iff ..).mpr ⟨u,w,x+y-k,mirrorQuota _ _ _ _ _ g,?_⟩
  have bound := ((quota_iff ..).mp g).1
  simp only [reverseSides]
  omega

theorem symmetry (j d x y a b p q z) :
    weighted j d x y a b p q=some z ↔ weighted j d y x b a q p=some (reverseSides z) :=
  ⟨fun h => mirror _ _ _ _ _ _ _ _ _ h,fun h => mirror _ _ _ _ _ _ _ _ _ h⟩

theorem known :
    weighted true 0 100 0 1 3 0 0=some ⟨75,0⟩ ∧
    weighted true 0 100 0 1 3 20 0=some ⟨55,0⟩ ∧
    weighted true 0 100 0 1 3 76 0=none ∧
    weighted true 0 10 90 1 3 0 0=some ⟨0,15⟩ ∧
    weighted true 0 25 75 1 3 0 0=some ⟨0,0⟩ ∧
    weighted true 0 100 0 0 0 0 0=none ∧
    weighted true 0 1 0 1 1 0 0=none ∧
    weighted false 0 100 0 1 3 0 0=none ∧
    weighted true 1 100 0 1 3 0 0=none := by decide
end Dogma.Personal.Team
