import Dogma.DepositBook




set_option autoImplicit false
namespace Dogma.Deposit

inductive Reading where | text | author
  deriving Repr, DecidableEq
inductive Entitlement where | pending | unstated | given (k : Payee)
  deriving Repr, DecidableEq

def follows : Reading → Phase → Entitlement
  | _, .held => .pending
  | _, .out .buyer => .given .buyer
  | .author, .out .seller => .given .seller
  | .text, .out .seller => .unstated

theorem follows_iff (r : Reading) (p : Phase) (k : Payee) :
    follows r p = .given k ↔ p = .out k ∧ (k = .buyer ∨ r = .author) := by
  cases p with
  | held => cases r <;> cases k <;> simp [follows]
  | out who => cases r <;> cases k <;> cases who <;> simp [follows]

theorem no_instruction (p : Phase) : follows .text p = .unstated ↔ p = .out .seller := by
  cases p with
  | held => simp [follows]
  | out who => cases who <;> simp [follows]

structure Yield where
  account : Key
  total : Nat
  paidBuyer : Nat
  paidSeller : Nat
  deriving Repr, DecidableEq

def fits (d : Contribution) (r : Reading) (p : Phase) (y : Yield) :=
  y.account == d.receipt.uid && decide (y.paidBuyer + y.paidSeller ≤ y.total) &&
    (y.paidBuyer == 0 || follows r p == .given .buyer) &&
    (y.paidSeller == 0 || follows r p == .given .seller)

theorem fits_iff (d : Contribution) (r : Reading) (p : Phase) (y : Yield) :
    fits d r p y = true ↔
     y.account = d.receipt.uid ∧ y.paidBuyer + y.paidSeller ≤ y.total ∧
     (0 < y.paidBuyer → p = .out .buyer) ∧ (0 < y.paidSeller → p = .out .seller ∧ r = .author) := by
  have u (n : Nat) (v : Prop) : (n = 0 ∨ v) ↔ (0 < n → v) := by
    constructor
    · rintro (h|h) hn
      · omega
      · exact h
    · intro h
      cases n with
      | zero => exact Or.inl rfl
      | succ n => exact Or.inr (h (Nat.zero_lt_succ n))
  simp [fits,follows_iff,u,and_assoc]

theorem unique_gain (d : Contribution) (r : Reading) (p : Phase) (y : Yield)
    (h : fits d r p y = true) :
    (y.paidBuyer = 0 ∨ y.paidSeller = 0) ∧
    y.paidBuyer + y.paidSeller + (y.total - y.paidBuyer - y.paidSeller) = y.total := by
  obtain ⟨_,s,b,c⟩ := (fits_iff d r p y).mp h
  refine ⟨?_,by omega⟩
  by_cases x : 0 < y.paidBuyer
  · by_cases z : 0 < y.paidSeller
    · have t := (b x).symm.trans (c z).1; contradiction
    · exact Or.inr (by omega)
  · exact Or.inl (by omega)

structure Offer where
  atPlace : Venue.Case
  payment : Item Delivery
  site : Nat
  due : Moment
  canPay : Bool
  sellerPrevents : Bool
  accepted : Bool
  deriving Repr, DecidableEq

def proper (a : Offer) :=
  a.canPay && a.atPlace.claim.direct a.payment && a.payment.what.units == a.atPlace.claim.units &&
  decide (a.site ∈ Venue.place a.atPlace) && a.payment.time.inside a.atPlace.born a.due

def excused (a : Offer) := proper a && a.sellerPrevents && !a.accepted
def pricePaid (a : Offer) := proper a && a.accepted
def titleByDirectPayment (a : Offer) (delivered : Bool) := delivered && pricePaid a

theorem shield (a : Offer) :
    excused a = true ↔ a.canPay = true ∧ Qualifies a.atPlace.claim a.payment ∧
      a.payment.what.units = a.atPlace.claim.units ∧ Venue.Legal .quote .all false a.atPlace a.site ∧
      a.payment.time.inside a.atPlace.born a.due = true ∧ a.sellerPrevents = true ∧ a.accepted = false := by
  simp [excused,proper,direct_iff,Venue.place,Venue.answers_iff,and_assoc]

theorem acceptance (a : Offer) (given : Bool) :
    titleByDirectPayment a given = true ↔ given = true ∧ proper a = true ∧ a.accepted = true := by
  simp [titleByDirectPayment,pricePaid]

theorem no_title (a : Offer) (given : Bool) (h : excused a = true) :
    pricePaid a = false ∧ titleByDirectPayment a given = false := by
  have n := ((shield a).mp h).2.2.2.2.2.2
  simp [titleByDirectPayment,pricePaid,n]

end Dogma.Deposit
