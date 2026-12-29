import Dogma.GuaranteeClosingFirst
import Dogma.GuaranteePossession


set_option autoImplicit false
namespace Dogma.Guarantee.End.Accord.Closing
open Ledger (Payment History total allowed)
def gross (x : File) := paid {x.source with history:=movements x}
def switch (x : File) (ys : List Accord.Delivery) :=
  {x with source:={x.source with items:=ys}}

theorem partLe (q p z : Item Payment → Bool) (xs : History) :
    total q ((xs.filter p).filter z)≤total q (xs.filter z) := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
    cases a : p e <;> cases b : z e <;> simp [List.filter,a,b,total] <;> omega

theorem smaller (x r) : paid (used r x)≤gross x := by
  exact partLe (allowed (text x.source) x.source.cut) (fun e => !aside r x e)
    (fun e => e.time.through x.source.cut) (movements x)

theorem untouched (x r) (no : ∀ e, aside r x e=false) : paid (used r x)=gross x := by
  have filt (ys : History) : ys.filter (fun e => !aside r x e)=ys := by
    induction ys with
    | nil => rfl
    | cons a as ih => simp [List.filter,no a,ih]
  simp only [paid,used,money,gross,text,filt]

theorem preserves {x r b n hs} (p : report r x=some (b,n,hs))
    (g : x.source.limit≤gross x ∨ (text x.source).last<x.source.cut.day) : b=true := by
  obtain ⟨fit,k,_,_⟩ := (complete ..).mp p
  apply k.mpr
  rcases g with enough|expired
  · by_cases z : (text x.source).last<x.source.cut.day ∨ ByChoice r x x.source.cut
    · exact Or.inr z
    · have no (e) : aside r x e=false := by
        cases v : aside r x e
        · rfl
        · exact False.elim (z (asideImplies v fit.1))
      have cap : paid (used r x)≤x.source.limit := fit.2.2.2.2.2.2.2.2.2.1.2.2.2.1
      exact Or.inl (Nat.le_antisymm cap ((untouched x r no).symm ▸ enough))
  · exact .inr (.inl expired)

theorem independent {x r r' b n hs y m ys} (p : report r x=some (b,n,hs))
    (u : n=x.source.limit ∨ (text x.source).last<x.source.cut.day)
    (items : List Accord.Delivery) (q : report r' (switch x items)=some (y,m,ys)) :
    b=true ∧ y=true := by
  have h : x.source.limit≤gross x ∨ (text x.source).last<x.source.cut.day := by
    rcases u with i|i
    · have a := ((complete ..).mp p).2.2.1
      exact Or.inl (by rw [←i,a];exact smaller ..)
    · exact .inr i
  exact ⟨preserves p h,preserves q h⟩
end Dogma.Guarantee.End.Accord.Closing
