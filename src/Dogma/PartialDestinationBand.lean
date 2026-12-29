import Dogma.PartialDestinationPosting





set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Personal.Cash.PartialDestination.Band
open Destination

def Maximal (n a b x y z : Nat) :=
  x≤a ∧ y≤b ∧ x+y+z=n ∧ (0<z → x=a ∧ y=b)

def low (n a b : Nat) := min n (a+b)-b
def high (n a : Nat) := min a n

theorem bounds (n a b x y z) : Maximal n a b x y z ↔
    low n a b ≤ x ∧ x ≤ high n a ∧ y=min n (a+b)-x ∧ z=n-(a+b) := by
  simp only [Maximal,low,high]
  omega

theorem anyAmount (n a b x) : (∃ y z, Maximal n a b x y z) ↔
    low n a b≤x ∧ x≤high n a := by simp [bounds]

theorem agrees (n a b x y z) : Maximal n a b x y z ↔ Maximal n b a y x z := by
  unfold Maximal
  omega

theorem single (n a b) (ha : 0<a) (hb : 0<b) (hn : 0<n) :
    (∀ x y z v w u, Maximal n a b x y z → Maximal n a b v w u →
      x=v ∧ y=w ∧ z=u) ↔ a+b≤n := by
  constructor
  · intro h
    have p : Maximal n a b (low n a b) (min n (a+b)-low n a b) (n-(a+b)) := by
      rw [bounds];unfold low high;omega
    have q : Maximal n a b (high n a) (min n (a+b)-high n a) (n-(a+b)) := by
      rw [bounds];unfold low high;omega
    have k := (h _ _ _ _ _ _ p q).1
    unfold low high at k
    omega
  intro s x y z v w u h g
  unfold Maximal at h g
  omega

structure Plan where
  first : Share
  second : Share
  remaining : Nat

def option (i : Input) (x : Nat) : Option Plan :=
  if check i then
    match front i.debts with
    | [a,b] =>
      let n := i.cash.units
      let s := a.bond.units+b.bond.units
      if decide (low n a.bond.units b.bond.units≤x ∧ x≤high n a.bond.units)
      then some ⟨⟨a,x⟩,⟨b,min n s-x⟩,n-s⟩ else none
    | _ => none
  else none

theorem option_iff (i x a b y z) :
    option i x=some ⟨⟨a,x⟩,⟨b,y⟩,z⟩ ↔
    Facts i ∧ front i.debts=[a,b] ∧ Maximal i.cash.units a.bond.units b.bond.units x y z := by
  rw [←check_iff,bounds]
  cases j : check i with
  | false => simp [option,j]
  | true =>
    cases k : front i.debts with
    | nil => simp [option,j,k]
    | cons u l =>
      cases l with
      | nil => simp [option,j,k]
      | cons v l =>
        cases l with
        | cons => simp [option,j,k]
        | nil =>
          by_cases h : u=a
          · subst u
            by_cases g : v=b
            · subst v; simp [option,j,k,and_assoc];omega
            · simp [option,j,k,g]
          · simp [option,j,k,h]

theorem noAddress {i x a b y z} (h : option i x=some ⟨⟨a,x⟩,⟨b,y⟩,z⟩) :
    choose i .article .absent=some (.stop .partialTie) ∧
    a.secured=false ∧ b.secured=false ∧ x+y+z=i.cash.units := by
  obtain ⟨j,k,u⟩ := (option_iff ..).mp h
  have neg (e) (m : e ∈ front i.debts) : e.secured=false := by
    obtain ⟨w,v,f⟩ := j.another
    exact Bool.eq_false_iff.mpr fun p =>
      Bool.noConfusion (f.symm.trans (((front_iff ..).mp m).2 p _ v))
  exact ⟨(tie_iff ..).mpr ⟨j,by simp [k]⟩,neg a (by simp [k]),neg b (by simp [k]),u.2.2.1⟩

end Dogma.Personal.Cash.PartialDestination.Band
