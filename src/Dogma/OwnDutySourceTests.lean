import Dogma.OwnDutySource
import Dogma.OwnDutyTests
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000
namespace Dogma.Personal.Transfer.Inheritance.OwnDuty.SourceFile.Tests
open Trial (data)
open Trials (due)
def report (n : Nat) :=
  let b := Collateral.Trial.matter 10 6 n
  {b with payment:={b.payment with i:={b.payment.i with scope:=.specified 7}}}
def checked (b : Collateral.Case) (e:=Evidence.no) :=
  beforeCash b data due .uncovered e
def replace (b : Collateral.Case) (x : Bond) :=
  {b with payment:={b.payment with secured:=x}}
def face := (report 0).payment.secured

theorem oneClaim :
    face.units=100 ∧ (report 0).payment.primary.b.units=10 ∧
    checked (report 0)=some (.ok [(.regular,some 6)]) ∧
    checked (report 0) .unknown=some (.ok [(.regular,some 6),(.statute,some 0)]) ∧
    Collateral.titleOf (report 0)=none ∧
    checked (report 6)=checked (report 0) ∧
    (Collateral.titleOf (report 6)).map (fun z => (z.held,z.successor.units))=some (4,6) ∧
    checked Trials.clash=some (.error .duplicate) := by
  repeat' first | apply And.intro | rfl

theorem different :
    inspect (replace (report 0) {face with key:=8}) data due .uncovered .no=
      .ok [(.regular,some 6)] ∧
    checked (replace (report 0) {face with key:=8})=none ∧
    checked (replace (report 0) {face with key:=100}) .unknown=none ∧
    checked (replace (report 0) {face with deal:=12})=none ∧
    checked (replace (report 0) {face with creditor:=3})=none ∧
    checked (replace (report 0) {face with object:=.money 2})=none ∧
    checked (replace (report 6) {face with key:=8})=none ∧
    Collateral.titleOf (replace (report 6) {face with key:=8})=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.Inheritance.OwnDuty.SourceFile.Tests
