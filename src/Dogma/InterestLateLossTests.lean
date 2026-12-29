import Dogma.InterestLateLoss
import Dogma.InterestRecordTests
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Overdue.Period.Damage.Entitlement.Record.Later
set_option maxHeartbeats 11000000
set_option maxRecDepth 27000
namespace Tests
open Damage.Tests (record)
open Entitlement.Tests (day grant)
open Period.Tests (yearly)
def limited (c : Case) := {c with book:={c.book with limit:=some ⟨.agreement,3⟩}}
def loss51 := record 51
def contract := limited day
def paper (p : Proof) (g : Ground := .sameDay) : Document :=
  ⟨⟨p,61,⟨4,3⟩,g⟩,day.fact,.retention,day.start⟩
def ask (c : Case) (p := loss51) (g : Ground := .sameDay) :=
  examine c Overdue.Trials.responsible yearly 365 (fun _ => 365) p (paper p g)
def parcel (n := 55) (a:=3) := ask (limited (grant 5 8 ⟨4,4⟩ a)) (record n)
def completed := grant 5 2 ⟨3,15⟩ 5000
def old (c : Case) :=
  check c Overdue.Trials.responsible yearly 365 (fun _ => 365) loss51 (paper loss51)
def granted := some (50,Verdict.allowed 1 0 1)
def lacking := some (50,Verdict.unsupported)
def different (a : Redress.Loss) := ask contract {loss51 with loss:=a}

theorem period :
    old contract=lacking ∧ old {contract with throughDay:=4}=granted ∧
    ask contract=granted ∧ ask {contract with throughDay:=4}=granted ∧
    ask contract (record 50)=some (50,.allowed 0 0 0) ∧
    ask day=some (150,.allowed 0 0 0) ∧
    ask {day with asOf:=⟨4,3⟩}=some (100,.allowed 0 0 0) ∧
    ask {day with throughDay:=5,asOf:=⟨4,3⟩}=some (100,.allowed 0 0 0) ∧
    ask completed=granted ∧ parcel=some (50,.allowed 5 3 2) ∧
    parcel 55 7=some (50,.allowed 5 5 0) ∧
    ask (limited (grant 5 8 ⟨3,19⟩)) (record 55)=some (50,.allowed 5 0 5) ∧
    ask (limited (grant 4 8 ⟨4,4⟩)) (record 55)=some (50,.allowed 5 0 5) := by
  repeat' first | apply And.intro | rfl

theorem grounds :
    ask contract loss51 (.independent .yes)=granted ∧
    ask contract loss51 (.independent .no)=some (50,.denied) ∧
    ask contract loss51 (.independent .unknown)=some (50,.unresolved) ∧
    ask contract loss51 (.independent .conflict)=some (50,.inconsistent) ∧
    ask {contract with book:={contract.book with complete:=4}}=none ∧
    ask {contract with asOf:=⟨4,2⟩}=lacking ∧ ask {contract with asOf:=⟨4,3⟩}=granted ∧
    ask contract {loss51 with known:=⟨4,4⟩}=lacking ∧
    different {loss51.loss with linked:=false}=lacking ∧
    different {loss51.loss with currency:=7}=lacking ∧
    different {loss51.loss with victim:=3}=lacking ∧
    different {loss51.loss with obligation:=9}=lacking ∧
    different {loss51.loss with atTime:=⟨3,11⟩}=lacking := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Overdue.Period.Damage.Entitlement.Record.Later
