import Dogma.ExchangeTrigger
import Dogma.WrittenIntentTests




set_option autoImplicit false
namespace Dogma.Exchange.Dependency.Character

theorem alone (p q d l r) :
    Bilateral.twoSided d p q r [l]=false := by
  rw [←Bool.not_eq_true,Bilateral.both_iff]
  simp [Bilateral.Direction]
  intro n _ a _ _ _b
  simp_all

def Different (a : Bond) (x y : Term) :=
  ∃ b n, (n=0 ∨ n=a.units) ∧ test b n x≠test b n y

theorem ends (a z : Bond) (x y : Term) (f : fits a.key y=true)
    (old : pair (fromTerm a z x)=true) (new : pair (fromTerm a z y)=false) :
    Different a x y := by
  obtain ⟨k,d,i,g,j,_,b,m,n,_u,v,low,high⟩ := (relation ..).mp old
  have left : test b 0 x=false := by
    cases r : test b 0 x with
    | false => rfl
    | true => have t := monotone x b _ _ (Nat.zero_le m) r; rw [low] at t; contradiction
  have right := monotone x b _ _ v high
  by_cases l : test b 0 x=test b 0 y
  · by_cases r : test b a.units x=test b a.units y
    · have h := (relation ..).mpr ⟨k,d,i,g,j,f,b,0,a.units,Nat.zero_le _,Nat.le_refl _,
        l.symm.trans left,r.symm.trans right⟩
      rw [new] at h; contradiction
    exact ⟨b,a.units,Or.inr rfl,r⟩
  exact ⟨b,0,Or.inl rfl,l⟩

theorem strictEnds (a z : Bond) (x y : Term) (f : fits a.key y=true)
    (old : pair (strict a z x)=true) (new : pair (strict a z y)=false) :
    Different a x y := by
  by_cases h : Different a x y
  · exact h
  have eq (b n) (u : n=0 ∨ n=a.units) : test b n x=test b n y := by
    by_cases k : test b n x=test b n y
    · exact k
    · exact False.elim (h ⟨b,n,u,k⟩)
  have left (b) := eq b 0 (Or.inl rfl)
  have right (b) := eq b a.units (Or.inr rfl)
  have k := ((relation ..).mp (strict_influences _ _ _ old)).2.2.2.2.2.1
  simp only [strict,pair,f,k,necessary,left,right] at old new
  rw [old] at new
  contradiction

theorem equalRule (a z : Bond) (x y : Term) (f : fits a.key y=true)
    (h : ∀ b n, n≤a.units → test b n x=test b n y)
    (old : pair (fromTerm a z x)=true) : pair (fromTerm a z y)=true := by
  cases k : pair (fromTerm a z y) with
  | true => rfl
  | false =>
    obtain ⟨b,n,bound,off⟩ := ends _ _ _ _ f old k
    exact False.elim (off (h b n (by omega)))

def half : Term := .receive 8 20
def twenty := sent (price 40) 20 6 ⟨1,3⟩

theorem change :
    pair (beforeGoods paid)=true ∧ pair (beforeGoods half)=true ∧
    delivery paid [twenty] ⟨1,3⟩ false=false ∧
    delivery half [twenty] ⟨1,3⟩ false=true ∧
    pair (beforeGoods .outside)=false ∧
    test false 40 paid=true ∧ test false 40 .outside=false ∧
    pair (beforeGoods dated)=true ∧ pair (beforeGoods surplus)=true := by
  repeat' first | apply And.intro | rfl

end Dogma.Exchange.Dependency.Character
