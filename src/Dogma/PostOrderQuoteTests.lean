import Dogma.PostOrderQuote
import Dogma.CostAdvanceTests
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 9000000
namespace Dogma.Cession.Cost.Advance.PostOrder.Tests
open Bank.Price.Test (company menu a)
open Advance.Tests (caseOf buyer letter cash)
open Bank.Tests (booking)
def sample (when : Moment) (xs : Journal := []) : File :=
  {caseOf xs 82 with bank := {company with proposal := ⟨51,when,menu 72,true,true⟩}}
def q (n : Nat) := {buyer with units := n}
def after : Moment := ⟨8,4⟩
def cut : Moment := ⟨8,7⟩
def sent : Moment := ⟨8,3⟩
def day := booking.booked
def later (n : Nat) := {q n with stage := .incurred}
def request := letter 61 cut 51 (q 70)
def payment := cash {a with time := ⟨8,8⟩, what := {a.what with units := 60}} 51
def order := sample after [request,payment]
def plain (x : File) (t : Moment) (n : Nat) := ask .proposal .spending x t (q n)

theorem boundary :
    day = ⟨9,2⟩ ∧ (sample after).bank.order.ordered = sent ∧
    may .proposal .spending (sample after) .wire cut (q 70) = some false ∧
    ask .proposal .instruction (sample after) cut (q 70) = some false ∧
    ask .paragraph .spending (sample after) cut (q 70) = some false ∧
    plain (sample after) cut 70 = some true ∧
    plain (sample after) cut 71 = some false ∧
    plain (sample after) sent 1 = some false ∧
    plain (sample after) day 1 = some false ∧
    plain (sample day) day 1 = some false ∧
    plain (sample sent) cut 70 = some true ∧
    plain (sample ⟨8,2⟩) cut 70 = some true := by
  repeat' first | apply And.intro | rfl

theorem journal :
    plain (sample after) cut 70 = some true ∧
    filedHere .proposal .spending (sample after) day request (q 70) = false ∧
    filedHere .proposal .spending order day request (q 70) = true ∧
    plain order payment.time 10 = some true ∧
    plain order payment.time 11 = some false ∧
    ask .proposal .spending order day (later 20) = some true ∧
    ask .proposal .spending order day (later 21) = some false ∧
    ask .proposal .spending order day {later 20 with targets := [3]} = some true ∧
    may .proposal .spending order .other payment.time (q 5) = some true ∧
    ask .proposal .spending order day {later 1 with targets := [9]} = some false ∧
    plain (sample cut [request]) cut 1 = none := by
  repeat' first | apply And.intro | rfl

def badLink := let x := sample after
  {x with bank := {x.bank with proposal := {x.bank.proposal with forOrder := 81}}}
def expired := let x := sample after
  {x with bank := {x.bank with proposal := {x.bank.proposal with tariff := {menu 72 with last := ⟨8,1⟩}}}}
theorem controls :
    plain badLink cut 1 = some false ∧ plain expired cut 1 = some false ∧
    ask .proposal .spending badLink day (later 80) = some true ∧
    plain (sample after [payment,request]) day 1 = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Cost.Advance.PostOrder.Tests
