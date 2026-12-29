import Dogma.EarnestBargain


set_option autoImplicit false
namespace Dogma.Earnest.Bargain
open Earnest.Paper (ruling)
open Earnest.Right (rights Serious)

def supports (x : Case) (t d : Moment) :=
  (evidence x t d).any (fun z => z.evidence==some x.folder.sale.id)

theorem supports_iff (x t d) : supports x t d=true ↔ ruling x.folder t d=some .earnest := by
  cases h : ruling x.folder t d with
  | none => simp [supports,evidence,h,Option.any]
  | some k =>
    cases k <;> simp [supports,evidence,h,Option.any,effect]
    exact Nat.ne_of_gt ((Paper.earnest ..).mp h).2.1

theorem proof (x t d) (h : supports x t d=true) :
    ∃ n, 0<n ∧ n≤x.folder.sale.price ∧
      x.folder.sale.id=x.folder.payment.contract ∧
      x.folder.payment.payer=x.folder.sale.buyer ∧ x.folder.payment.recipient=x.folder.sale.seller ∧
      x.folder.payment.money=true ∧ x.folder.payment.transferred.through t=true ∧
      x.folder.sale.buyer≠x.folder.sale.seller ∧ x.folder.payment.sum=n := by
  obtain ⟨_,p,k,_⟩ := (Paper.earnest ..).mp ((supports_iff ..).mp h)
  exact ⟨_,p,k,(Earnest.paid _ _ _ _ p).mp rfl⟩

theorem functions {x t d} (s : supports x t d=true) (i : formed x d=true) (h : order x t=true) :
    let z := tender x t
    let y := x.folder
    evidence x t d=some ⟨z,some y.sale.id,true,true⟩ ∧
    priceLeft x t d=some (x.offer.price-z,payable x t) ∧
    Received (exchange x).second t [paid x] z ∧
    ∀ w, Serious y w t →
      rights y {w with liable:=y.sale.buyer} t d=some
        ⟨y.sale.buyer,y.sale.seller,⟨0,z,0⟩,w.damages-z,y.payment.recipient,y.payment.payer⟩ ∧
      rights y {w with liable:=y.sale.seller} t d=some
        ⟨y.sale.seller,y.sale.buyer,⟨z,0,z⟩,w.damages-z,y.payment.recipient,y.payment.payer⟩ := by
  have r := (supports_iff ..).mp s
  have p : 0<tender x t := ((Paper.earnest ..).mp r).2.1
  have u := (calculation x t d _ _).mpr ⟨i,h,.inl r,p,rfl,rfl⟩
  exact ⟨by simp [evidence,effect,r,p],u,(debt u).2,fun w a => Right.both _ _ _ _ a r⟩
end Dogma.Earnest.Bargain
