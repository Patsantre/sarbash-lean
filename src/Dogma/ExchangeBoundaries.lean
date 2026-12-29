import Dogma.ExchangeCharacter

set_option autoImplicit false
namespace Dogma.Exchange.Dependency.Character

theorem preserve (a z : Bond) (x y : Term)
    (i : fits a.key x=true) (j : fits a.key y=true)
    (h : ∀ b n, (n=0 ∨ n=a.units) → test b n x=test b n y) :
    pair (fromTerm a z x)=pair (fromTerm a z y) ∧
    pair (strict a z x)=pair (strict a z y) := by
  have l (b) := h b 0 (.inl rfl)
  have r (b) := h b a.units (.inr rfl)
  simp only [fromTerm,pair,i,j,separates,strict,necessary,l,r,and_self]

theorem wrongKey (n : Nat) (w : Bool) :
    test w n (.receive 8 17)=test w n (.receive 9 17) ∧
    pair (beforeGoods (.receive 8 17))=true ∧ pair (beforeGoods (.receive 9 17))=false ∧
    pair (strict (price 40) (goods 4) (.receive 8 17))=true ∧
    pair (strict (price 40) (goods 4) (.receive 9 17))=false := by
  repeat' first | apply And.intro | rfl

open Bilateral.Intent.Written Bilateral.Intent.Written.Trials
theorem unchangedWords :
    purchase old list first (testimony first)=true ∧
    words {old with tied:=.unknown} first (testimony first)=true ∧
    fitsBoth {old with tied:=.unknown} list first=true ∧
    purchase {old with tied:=.unknown} list first (testimony first)=false := by
  repeat' first | apply And.intro | rfl

end Dogma.Exchange.Dependency.Character
