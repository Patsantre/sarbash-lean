import Dogma.SecondaryPrefixLimits
import Dogma.SecondDemandTests
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Dogma.Secondary.Means.Instant.Presentation.Prefix.Tests
open Dogma.Secondary.Trials Test

def first (n := 40) (p := 0) := paid false n 10 ⟨2,p⟩
def nextPayment (n := 20) (p := 4) := paid false n 11 ⟨6,p⟩
def book (xs : List Offset.Register.Event) (n := 60) (w := 60) (funds := 0)
    (pair := noOther) :=
  let req := {call with what:={call.what with amount:=n}}
  {item funds pair w with entries:=xs,history:=⟨req,some (reply w (some last))⟩}
def query (n : Nat) (a : Docket) (full := Evidence.yes) := reviewAt {} a (send n) full

theorem initialCall :
    opening (book [first,nextPayment])=⟨40,60,0⟩ ∧
    rest (book [first,nextPayment])=[nextPayment] ∧
    query 60 (book [first])=some (.assessed .yes) ∧
    query 61 (book [first])=some (.assessed .no) ∧
    query 60 (book [first] 61)=some (.oversized 60) ∧
    query 60 (book [first] 60 0)=some (.assessed .no) ∧
    query 60 (book [first 100])=some (.spent 0) ∧
    query 1 (book [first 110])=some (.spent 10) ∧
    query 1 (book []) .unknown=none ∧ query 1 (book [first 100]) .conflict=none ∧
    query 1 (book [first 40 1])=none ∧
    query 60 (book [first 40 2])=some (.assessed .unknown) ∧
    query 20 (book [first 40 2])=some (.assessed .yes) := by
  repeat' first | apply And.intro | rfl

theorem laterPayment :
    query 40 (book [first,nextPayment])=some (.assessed .yes) ∧
    query 41 (book [first,nextPayment])=some (.assessed .no) ∧
    query 1 (book [first,nextPayment 60])=some (.assessed .no) ∧
    query 1 (book [first,nextPayment 60 5])=none ∧
    query 60 (book [first,nextPayment 60 6])=some (.assessed .yes) ∧
    query 1 (book [first,{nextPayment with uid:=10}])=none ∧
    query 1 (book [first,{nextPayment with uid:=3}])=none ∧
    query 1 (book [{first with uid:=5}])=none ∧
    query 1 (book [{first with uid:=8}])=none ∧
    query 1 (book [{first with deal:=18}])=none ∧
    query 1 (book [{first with what:=.payment ⟨7,2,3,.money 1,40⟩}])=none := by
  repeat' first | apply And.intro | rfl

theorem means :
    query 1 (book [first] 60 60 60)=some (.assessed .no) ∧
    query 1 (book [first] 60 60 0 facts)=some (.assessed .no) ∧
    covered (residual (book [first] 60 60 60))=[[60,0,60,0,0,0,0,0]] ∧
    covered (residual (book [first] 60 60 0 facts))=[[60,60,0,0,0,0,0,0]] ∧
    covered (residual (book [first,nextPayment 60]))=[[0,0,0,0,0,0,60,0]] := by
  repeat' first | apply And.intro | rfl

end Dogma.Secondary.Means.Instant.Presentation.Prefix.Tests
