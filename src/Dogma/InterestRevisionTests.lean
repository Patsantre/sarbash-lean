import Dogma.InterestRevisedSum
import Dogma.InterestLateLossTests
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 27000
namespace Dogma.Overdue.Period.Damage.Entitlement.Record.Later.Revision.Tests
open Damage.Tests (record)
open Period.Tests (yearly)
open Later.Tests (completed paper limited old)
def first := paper (record 55)
def transfer (k : Key) (t : Moment) (n : Nat) (to:=5) : Item Delivery :=
  ⟨k,1,t,⟨8,4,to,.money 9,n⟩⟩
def after (p : List (Item Delivery)) :=
  {completed with book:={completed.book with payments:=completed.book.payments++p}}
def money := [transfer 66 ⟨4,4⟩ 3,transfer 67 ⟨5,1⟩ 2]
def oldDate := Moment.mk 4 8
def newDate := Moment.mk 5 5
def value (n : Nat) : Amendment := ⟨61,update first 62 ⟨5,2⟩ newDate n⟩
def latest (n : Nat) : Amendment := ⟨62,update (value 65).next 63 ⟨5,6⟩ ⟨5,7⟩ n⟩
def attempt (xs : List Amendment) (ps:=money) (t:=Moment.mk 5 9) (d:=first) :=
  assess {after ps with asOf:=t} Overdue.Trials.responsible yearly 365 (fun _ => 365) d xs
def revise (n : Nat) (ps:=money) (t:=Moment.mk 5 9) := attempt [value n] ps t
def moved (s : Moment) :=
  let d := (value 65).next
  let p := d.finding.proof
  {d with finding:={d.finding with proof:={p with loss:={p.loss with atTime:=s}}}}
def future := money++[transfer 61 ⟨5,8⟩ 1]

theorem loss :
    attempt []=some (50,.allowed 5 5 0) ∧
    revise 65 money oldDate=some (50,.allowed 5 3 2) ∧
    revise 65 money ⟨5,4⟩=some (50,.allowed 5 5 0) ∧
    revise 65 money newDate=some (50,.allowed 15 5 10) ∧
    revise 65=some (50,.allowed 15 5 10) ∧
    revise 65 [transfer 66 ⟨4,4⟩ 3 9,transfer 67 ⟨5,1⟩ 2]=some (50,.allowed 15 2 13) ∧
    attempt [value 65,latest 54]=some (50,.allowed 4 4 0) ∧
    attempt [value 65,latest 49]=some (50,.allowed 0 0 0) ∧
    attempt [⟨61,moved ⟨5,0⟩⟩]=none ∧
    attempt [] money ⟨5,9⟩ (moved ⟨5,0⟩)=some (50,.allowed 15 2 13) := by
  repeat' first | apply And.intro | rfl

theorem links :
    revise 65 future ⟨5,6⟩=some (50,.allowed 15 5 10) ∧
    revise 65 future ⟨5,8⟩=none ∧ revise 65 future=none ∧
    attempt [latest 65]=none ∧ attempt [value 65,value 65]=none ∧
    attempt [⟨61,update first 62 ⟨5,6⟩ newDate 65⟩]=none ∧
    attempt [⟨61,update first 61 ⟨5,2⟩ newDate 65⟩]=none ∧
    attempt [⟨61,update first 66 ⟨5,2⟩ newDate 65⟩]=none ∧
    attempt [⟨61,update first 8 ⟨5,2⟩ newDate 65⟩]=none ∧
    attempt [⟨61,update (paper (record 55) (.independent .yes)) 62 ⟨5,2⟩ newDate 65⟩]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Period.Damage.Entitlement.Record.Later.Revision.Tests
