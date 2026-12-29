import Dogma.WeeklyDocket
import Dogma.WeeklyObligationTrials
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 9900000
namespace Dogma.Forfeit.Period.Fixed.Docket.Tests
open Test Redress

def actualCase (d : Nat) : Incident := ⟨principal,⟨d,0⟩,.missing⟩
def file (item : Incident) : Story := {s with proof:=fun d =>
  {s.proof d with breach:=if d=4 then item else actualCase d}}
def real := file (actualCase 4)
def alien := file ⟨{principal with key:=999},⟨4,0⟩,.missing⟩
def who := file ⟨{principal with debtor:=3},⟨4,0⟩,.missing⟩
def whenDay := file ⟨principal,⟨4,1⟩,.missing⟩
def what := file ⟨principal,⟨4,0⟩,.defective⟩
def run (h : Story) (n : Nat) := read written h allDays .complete n

theorem oldAndNew :
    Test.due 7 alien=some 7 ∧ Test.due 14 alien=some 14 ∧
    run real 7=some 7 ∧ run real 14=some 14 ∧
    run alien 3=some 0 ∧ run alien 4=none ∧ run alien 7=none ∧ run alien 14=none ∧
    run who 7=none ∧ run whenDay 7=none ∧ run what 7=none ∧
    Test.due 7 s=some 7 ∧ run s 7=none := by
  repeat' first | apply And.intro | rfl

theorem oneWeek :
    together written real choices [(6,0),(8,7)]=true ∧
    together written real choices [(6,7),(8,14)]=true ∧
    together written real choices [(6,0),(8,14)]=false ∧
    together written alien choices [(6,0),(8,7)]=false ∧
    together written alien choices [(6,7),(8,14)]=false := by
  repeat' first | apply And.intro | rfl

def unclear := {real with proof:=fun d => if d=4 then
  {real.proof d with wrongful:=⟨⟨d,0⟩,.unknown⟩} else real.proof d}
def noFourth : Choice := fun d => d != 4
theorem possible :
    linked unclear 7=true ∧ good (history written unclear) noFourth 7=true ∧
    good (history written unclear) allDays 7=true ∧
    read written unclear noFourth .complete 7=none ∧ run unclear 7=some 7 := by
  repeat' first | apply And.intro | rfl
end Dogma.Forfeit.Period.Fixed.Docket.Tests
