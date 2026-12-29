import Dogma.CessionWholeTests
import Dogma.ForcedTitle

set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Cession.Ban.Variants

theorem listed_iff (v r e t b other z)
    (h : b.sale.enforcement=true ∨ b.sale.bankruptcy=true) :
    outcome v .listed r e t b other=some z ↔
      Change r e t true z ∧ b.sale=procedure e.cause ∧ other=true := by
  rw [outcome_iff]
  have k := (no_private_immunity v r e.move t b h).2.2
  cases p : transaction e.cause <;> simp [reviewBasis,p,Treatment.defeated,k]

open Trials
open Cession.Trials (m)
theorem proceedings :
    judicial .listed (sale false true)=some (splitAt goods m 100) ∧
    judicial .listed (sale true false)=some (splitAt goods m 100) ∧
    judicial .listed (sale true false) false=none ∧
    judicial .cumulative (sale false true)=none ∧
    judicial .cumulative (sale true false)=none ∧
    judicial .cumulative (sale true true)=some (splitAt goods m 100) ∧
    judicial .cumulative {sale true false with action:=none}=some (splitAt goods m 100) ∧
    (assess .systematic .cumulative goods m today {sale true false with action:=none}).broken=true := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Ban.Variants

namespace Dogma.Cession.Bank.Whole.Variants
open Cession.Trials (m)
open Mail.Trials (inbox oral letter endDay)
open Bank.Tests (share tariff remit former)

def disposition (v : Mail.Reading) (ls : List Mail.Letter) (a : Charge := tariff) :=
  (review share {remit with amount:=100} {former with amount:=100}
    endDay a .paragraph (inbox ls v)).map fun z =>
    (z.recipient,z.scope,z.options.map Range.effective,z.expense.map Cost.Balance.openSum)

theorem oralEffect :
    disposition .writing [oral]=some (3,.eitherPart,some 100,some 2) ∧
    disposition .oralAlso [oral]=some (3,.retained,some 60,some 2) ∧
    disposition .writing [letter m 3 9 1]=some (3,.retained,some 60,some 2) ∧
    disposition .writing [letter m 3 9 2]=some (3,.timingOpen,none,some 2) ∧
    disposition .writing [letter m 3 9 3]=some (3,.eitherPart,some 100,some 2) ∧
    disposition .writing [oral] {tariff with usual:=4}=some (3,.eitherPart,some 100,some 0) ∧
    disposition .writing [oral] {tariff with customer:=7}=some (3,.eitherPart,some 100,none) := by
  repeat' first | apply And.intro | rfl

def paid (id day who amount : Nat) : Item Cost.Entry :=
  ⟨id,m.deal,⟨day,1⟩,.paid m ⟨m.id,who,m.debtor,.money 1,amount⟩⟩




def costAfter (xs : List (Item Cost.Entry)) (a : Charge := tariff) :=
  let p := {former with amount:=100}
  if matchesFee share p a then
    (Cost.review .paragraph .item (source share) endDay (fee p a :: xs)).map fun z =>
      (p.amount+a.charged,p.amount+a.usual,z.offset,z.openSum,p.amount+a.charged-z.offset,z.excess,p.amount+a.charged-z.offset-z.excess)
  else none

theorem outlay :
    costAfter []=some (104,102,0,2,104,0,104) ∧
    costAfter [] {tariff with necessary:=false}=some (104,102,0,0,104,0,104) ∧
    costAfter [paid 53 10 3 1]=some (104,102,1,1,103,0,103) ∧
    costAfter [paid 53 10 3 1,paid 54 11 6 1]=some (104,102,2,0,102,0,102) ∧
    costAfter [paid 53 10 3 1,paid 54 11 6 2]=some (104,102,2,0,102,1,101) ∧
    costAfter [paid 53 10 8 2]=some (104,102,0,2,104,0,104) ∧
    costAfter [paid 53 10 6 1,paid 53 11 3 1]=none ∧
    costAfter [paid 52 10 6 1]=none ∧
    costAfter [] {tariff with posting:=51}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Bank.Whole.Variants
