import Dogma.DepositMatter

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Deposit.Directions.Matter
open Trials

theorem cannotGrant (f d xs t r y s) (refused : Left f xs t s) :
    request f d xs t r y .seller (.sale s) = none ∧
    ∀ n, unpaid f d xs t r y (.sale s) ≠ some (.seller,n) := by
  have w := (left_iff ..).mpr refused
  refine ⟨by simp [request,guard,w],?_⟩
  intro n g
  have wrong := (saleIncome f d xs t r y s .seller n g).2.1 rfl
  rw [wrong] at w; contradiction

theorem titleNeedsFile (f d xs t r y k land)
    (cash : price f.debt.object = true) (h : release f = .title land) :
    request f d xs t r y k .general = none ∧ unpaid f d xs t r y .general = none := by
  cases u : remaining f d xs t r y <;> simp [unpaid,Option.filter,u,request,guard,h,title,cash]

def ask (s : Sale) (k : Payee := .seller) (cut : Moment := ⟨8,2⟩) :=
  request realty (tender realty) (apartment 80 .seller) cut .author ⟨1,5,0,0⟩ k (.sale s)
def rest (s : Sale) (k : Payee := .seller) :=
  let y : Yield := if k=.seller then ⟨1,5,0,2⟩ else ⟨1,5,2,0⟩
  unpaid realty (tender realty) (apartment 80 k) ⟨8,3⟩ .author y (.sale s)
def atPosition (pos : Nat) := contract false (some (cancellation 20 7 pos))
def aliasID (pos : Nat) := contract false (some {cancellation 20 8 pos with uid:=9})

theorem cashAndLaw :
    prospect realty (tender realty) (apartment 80 .seller) ⟨8,2⟩ .author ⟨1,5,0,0⟩ .seller =
      some (20,.money 1,100,some 5) ∧
    ask (renounced false) = none ∧ ask (renounced false) .buyer = some (10,.money 1,100,some 5) ∧
    view realty (apartment 80 .seller) ⟨8,3⟩ = some (.out .seller) ∧
    remaining realty (tender realty) (apartment 80 .seller) ⟨8,3⟩ .author ⟨1,5,0,2⟩ =
      some (.seller,3) ∧
    rest (renounced false) = none ∧ rest (renounced false) .buyer = some (.buyer,3) ∧
    ask (renounced true) = some (20,.money 1,100,some 5) ∧
    rest (renounced true) = some (.seller,3) ∧
    ask (contract false (some (cancellation 21 7 4))) = some (20,.money 1,100,some 5) := by
  repeat' first | apply And.intro | rfl

theorem strictOrder :
    ask (atPosition 6) = some (20,.money 1,100,some 5) ∧
    ask (atPosition 5) = none ∧ ask (atPosition 4) = none ∧
    rest (atPosition 6) = some (.seller,3) ∧ rest (atPosition 5) = none ∧
    ask (aliasID 4) = some (20,.money 1,100,some 5) ∧
    ask (aliasID 4) .seller ⟨8,4⟩ = none ∧
    ask (contract false (some {cancellation 20 7 6 with uid:=9})) = none ∧
    ask (contract false none) .seller ⟨7,4⟩ = none ∧
    ask (contract false none) .seller ⟨7,5⟩ = some (20,.money 1,100,some 5) ∧
    request realty (tender realty) (apartment 80 .seller) ⟨8,2⟩ .author ⟨1,5,0,0⟩ .seller
      .incomplete = none ∧
    unpaid realty (tender realty) (apartment 80 .seller) ⟨8,3⟩ .author ⟨1,5,0,2⟩ .general =
      none ∧
    unpaid money (tender money) (splitPath money .seller) ⟨8,3⟩ .author ⟨1,5,0,2⟩ .general =
      some (.seller,3) := by
  repeat' first | apply And.intro | rfl

theorem paperIncome (f d xs t r y k s) (h : f.debt.object = .right s) :
    request f d xs t r y k .general = prospect f d xs t r y k ∧
    unpaid f d xs t r y .general = remaining f d xs t r y := by
  cases u : remaining f d xs t r y <;> simp [request,unpaid,guard,h,price,Option.filter,u]

theorem paper620 :
    request paperSale (tender paperSale) paperReturn ⟨8,2⟩ .author ⟨1,9,0,0⟩ .buyer .general =
      some (paperSale.debt.debtor,.right 72,100,some 9) ∧
    request paperSale (tender paperSale) paperReturn ⟨8,2⟩ .author ⟨1,9,0,0⟩ .seller .general =
      none ∧
    unpaid paperSale (tender paperSale) paperReturn ⟨8,3⟩ .author ⟨1,9,4,0⟩ .general =
      some (.buyer,5) ∧
    unpaid paperSale (tender paperSale) paperReturn ⟨8,3⟩ .author ⟨1,9,4,0⟩ .incomplete =
      none ∧
    unpaid paperSale (tender paperSale) paperReturn ⟨8,3⟩ .author ⟨1,9,4,0⟩
      (.sale (renounced false)) = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Deposit.Directions.Matter
