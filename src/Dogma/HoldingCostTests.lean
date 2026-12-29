import Dogma.HoldingCost
import Dogma.DebtorCreditTests
set_option autoImplicit false
namespace Dogma.Overdue.Period.Discipline.Comparison.Holding.Tests
open Trials (story atK atD docs retail bank mainChoice offer liable afterPayment)
def year : Case := {story with throughDay:=5}
def throughFirst (c : Case) : Case := {c with book:={c.book with limit:=some ⟨.agreement,4⟩}}
def capped := throughFirst year
def half (_ : Nat) := 2
def rates := [retail 21 700,retail 22 400,bank 21 1500,bank 22 1700]
def ask : Inquiry := {mainChoice with papers:=docs atK rates,deposits:=⟨atD,rates,.yes⟩}
def spot : Market := ⟨22,rates,.yes⟩
def loan (n : Nat) := {offer n with throughDay:=5}
def compare (c : Case) (o : Opportunity) :=
  (bill .quotation c liable ask.papers 2 half,credit c ask 2 half o,signal .quotation c liable ask 2 half o)
def part (p t n : Nat) := throughFirst {(afterPayment p t n) with throughDay:=5}

theorem reverse :
    cost .quotation capped liable ask 2 half (loan 400)=some 200 ∧
    stimulus .quotation capped liable ask 2 half (loan 400)=some (0,150) ∧
    compare capped (loan 400)=(some 350,some 400,some (50,0)) ∧
    deposit .quotation capped liable ask spot 2 half=some 200 ∧
    deemed capped ask spot 2 half=some 400 ∧
    compare year (loan 400)=(some 700,some 400,some (0,300)) := by
  repeat' first | apply And.intro | rfl

theorem pressure :
    hypotheticalSignal .quotation year liable ask 2 half (loan 1600) 0=some (100,0) ∧
    hypotheticalSignal .quotation year liable ask 2 half (loan 1600) 200=some (0,100) ∧
    signal .quotation year liable ask 2 half (loan 1600)=some (900,0) := by
  repeat' first | apply And.intro | rfl

theorem partialReturn :
    compare (part 52 9 2500) (loan 400)=(some 350,some 350,some (0,0)) ∧
    compare (part 52 9 2550) (loan 400)=(some 350,some 349,some (0,1)) ∧
    compare (part 52 9 2450) (loan 400)=(some 350,some 351,some (1,0)) ∧
    compare (part 52 7 2500) (loan 400)=(some 263,some 300,some (37,0)) ∧
    compare (part 53 9 2500) (loan 400)=(some 350,some 400,some (50,0)) ∧
    compare (part 52 9 10000) (loan 400)=(some 350,some 200,some (0,150)) := by
  repeat' first | apply And.intro | rfl

theorem addressed :
    compare capped (offer 400)=(some 350,none,none) ∧
    compare capped {loan 400 with borrower:=52}=(some 350,none,none) ∧
    compare capped {loan 400 with comparable:=.unknown}=(some 350,none,none) ∧
    compare capped {loan 400 with feasible:=.no}=(some 350,none,none) := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Period.Discipline.Comparison.Holding.Tests
