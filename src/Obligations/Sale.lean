import Obligations.Basic






namespace Obligations

structure Sale (Party Item : Type) (Price : Type := Nat) where
  seller : Party
  buyer : Party
  item : Item
  price : Price

abbrev Sale.priceRubles (s : Sale Party Item) : Nat := s.price

inductive SaleAct (Item : Type) where
  | transferOwnership (item : Item)
  | pay (rubles : Nat)
  | payWithKopecks (rubles : Nat) (kopecks : {n : Nat // 0 < n ∧ n < 100})
  deriving DecidableEq



def SaleAct.fromKopecks {Item : Type} (amount : Nat) : SaleAct Item :=
  if whole : amount % 100 = 0 then .pay (amount / 100)
  else .payWithKopecks (amount / 100) ⟨amount % 100, Nat.zero_lt_of_ne_zero whole,
    Nat.mod_lt _ (by decide)⟩

@[simp] theorem SaleAct.wholeRubles {Item : Type} (rubles : Nat) :
    SaleAct.fromKopecks (Item := Item) (rubles * 100) = .pay rubles := by
  simp [SaleAct.fromKopecks, Nat.mul_div_cancel _ (by decide : 0 < 100)]

namespace Sale

def delivery {Party Item Price : Type} (s : Sale Party Item Price) : Obligation Party (SaleAct Item) where
  debtor := s.seller
  creditor := s.buyer
  content := .perform (.transferOwnership s.item)

variable {Party Item : Type} (s : Sale Party Item)

def payment : Obligation Party (SaleAct Item) where
  debtor := s.buyer
  creditor := s.seller
  content := .perform (.pay s.priceRubles)


def PrincipalClaim (claimant respondent : Party) (requested : Content (SaleAct Item)) : Prop :=
  s.delivery.MatchesClaim claimant respondent requested ∨
  s.payment.MatchesClaim claimant respondent requested


theorem deliveryClaim_iff (claimant respondent : Party) (item : Item) :
    s.PrincipalClaim claimant respondent (.perform (.transferOwnership item)) ↔
      claimant = s.buyer ∧ respondent = s.seller ∧ item = s.item := by
  simp [PrincipalClaim, delivery, payment, Obligation.MatchesClaim]


theorem priceClaim_iff (claimant respondent : Party) (amount : Nat) :
    s.PrincipalClaim claimant respondent (.perform (.pay amount)) ↔
      claimant = s.seller ∧ respondent = s.buyer ∧ amount = s.priceRubles := by
  simp [PrincipalClaim, delivery, payment, Obligation.MatchesClaim]



theorem buyerCannotClaimPrice (different : s.buyer ≠ s.seller) :
    ¬ s.PrincipalClaim s.buyer s.seller (.perform (.pay s.priceRubles)) := by
  intro claim
  exact different ((s.priceClaim_iff _ _ _).mp claim).1



def withAgreedPrice (newPrice : Nat) : Sale Party Item :=
  { s with price := newPrice }


theorem priceChangePreservesDeliveryClaim (newPrice : Nat) (claimant respondent : Party)
    (item : Item) :
    (s.withAgreedPrice newPrice).PrincipalClaim claimant respondent
        (.perform (.transferOwnership item)) ↔
      s.PrincipalClaim claimant respondent (.perform (.transferOwnership item)) := by
  rw [deliveryClaim_iff, deliveryClaim_iff]
  rfl



theorem priceChangeReplacesPriceClaim (newPrice : Nat) (changed : s.priceRubles ≠ newPrice) :
    (s.withAgreedPrice newPrice).PrincipalClaim s.seller s.buyer (.perform (.pay newPrice)) ∧
    ¬ (s.withAgreedPrice newPrice).PrincipalClaim s.seller s.buyer (.perform (.pay s.priceRubles)) := by
  simpa [priceClaim_iff, withAgreedPrice, priceRubles] using changed

end Sale
end Obligations
