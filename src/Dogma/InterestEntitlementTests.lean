import Dogma.InterestEntitlement
import Dogma.InterestDamageTests
set_option autoImplicit false
set_option maxHeartbeats 10500000
set_option maxRecDepth 26000
namespace Dogma.Overdue.Period.Damage.Entitlement.Tests
open Overdue.Trials (responsible)
open Overdue.Period.Tests (yearly)
open Overdue.Period.Damage.Tests (trial record loss)
def day := {trial with throughDay:=3}
def proof (n : Nat) := {record n with loss:={loss n with atTime:=⟨3,13⟩}}
def document (n : Nat) (g : Ground) : Finding := ⟨proof n,61,⟨4,3⟩,g⟩
def free (_ : Nat) := Evidence.no
def ask (n : Nat) (u : Nat → Evidence) (e : Finding) (c := day) :=
  review c u yearly 365 (fun _ => 365) (proof n) e
def independent (a : Evidence) := ask 1 free (document 1 (.independent a))

theorem contrast :
    recover .offset day free yearly 365 (fun _ => 365) (some (proof 1))=some ⟨0,some 1⟩ ∧
    ask 1 free (document 1 .sameDay)=some (0,.denied) ∧
    ask 1 responsible (document 1 .sameDay)=some (50,.allowed 0 0 0) ∧
    independent .yes=some (0,.allowed 1 0 1) ∧ independent .no=some (0,.denied) ∧
    independent .unknown=some (0,.unresolved) ∧ independent .conflict=some (0,.inconsistent) ∧
    ask 1 free (document 2 (.independent .yes))=some (0,.unsupported) ∧
    ask 1 free {document 1 .sameDay with key:=22}=some (0,.unsupported) ∧
    ask 1 free {document 1 .sameDay with date:=⟨5,10⟩}=some (0,.unsupported) := by
  repeat' first | apply And.intro | rfl

def grant (to k : Nat) (t : Moment) (a := 3) :=
  let e : Item Delivery := ⟨60,1,t,⟨k,4,to,.money 9,a⟩⟩
  {day with book:={day.book with payments:=day.book.payments++[e]}}
def collect (c : Case) := ask 55 responsible (document 55 .sameDay) c

theorem once :
    collect day=some (50,.allowed 5 0 5) ∧
    collect (grant 5 8 ⟨3,14⟩)=some (50,.allowed 5 3 2) ∧
    collect (grant 5 8 ⟨3,14⟩ 9)=some (50,.allowed 5 5 0) ∧
    collect (grant 6 8 ⟨3,14⟩)=some (50,.allowed 5 0 5) ∧
    collect (grant 5 9 ⟨3,14⟩)=some (50,.allowed 5 0 5) ∧
    collect (grant 5 8 ⟨5,10⟩)=some (50,.allowed 5 0 5) ∧
    collect (grant 5 8 ⟨3,12⟩)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Overdue.Period.Damage.Entitlement.Tests
