import Dogma.TaxHearing
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 25000000
namespace Dogma.Indemnify.Increase.Tax.Petition.Tests
open Indemnify.Trials (day window loss)

def w := {window with attribution:=.direct}
def item := loss Tax.personal 32 100
def refusalAt (m : Nat) := {Tax.refusal with amount:=m}
def data (r : Refusal) (fig := some (r.amount,day 18)) : Quantified :=
  ⟨Ledger.Tests.report r item,fig⟩
def ask (a : Nat) : Demand := ⟨1,2,31,7,12,32,32,a,day 19⟩
def f (m : Nat) := Ledger.Tests.file (refusalAt m) none
def possibility (r : Refusal) (fig := some (r.amount,day 18)) (t := day 19) :=
  right (Ledger.Tests.file r none) w item (data r fig) t
def check (q : Demand) (v := Reading.entire) :=
  canAsk v (f 30) w item (data (refusalAt 30)) q
def proposal (m r : Nat) (a : Option Nat) (v := Reading.entire) :=
  let j := a.map fun b => {Tax.judgment with gross:=100,award:=b}
  process v {f m with act:=j} w item (data (refusalAt m)) (ask r)

theorem separate :
    possibility (refusalAt 1)=some 1 ∧ possibility (refusalAt 30)=some 30 ∧
    proposal 1 1 none=some (.awaitingAct 100 .waiting) ∧
    proposal 30 30 none=proposal 1 1 none ∧
    right {f 30 with issue:=false} w item (data (refusalAt 30)) (day 19)=some 30 ∧
    process .entire {f 30 with issue:=false} w item (data (refusalAt 30)) (ask 30)=none ∧
    check (ask 30)=true ∧ check (ask 31)=false ∧ check (ask 29)=false ∧
    check (ask 29) .part=true ∧ check (ask 31) .part=false ∧ check (ask 0) .part=false := by
  repeat' first | apply And.intro | rfl

theorem parties :
    check {ask 30 with person:=2}=false ∧ check {ask 30 with opponent:=3}=false ∧
    check {ask 30 with agreement:=32}=false ∧ check {ask 30 with number:=8}=false ∧
    check {ask 30 with investigation:=13}=false ∧ check {ask 30 with item:=33}=false ∧
    check {ask 30 with unit:=33}=false ∧ check {ask 30 with filed:=⟨19,1⟩}=false ∧
    check {ask 30 with filed:=day 17}=false ∧
    check {ask 30 with filed:=day 18}=true ∧
    possibility {refusalAt 30 with owner:=1}=none ∧
    possibility {refusalAt 30 with agency:=1}=none := by
  repeat' first | apply And.intro | rfl

theorem unknown :
    possibility (refusalAt 30) none=none ∧
    possibility (refusalAt 30) (some (31,day 18))=none ∧
    possibility (refusalAt 30) (some (30,⟨19,1⟩))=none ∧
    possibility {refusalAt 30 with finding:=⟨⟨19,1⟩,.yes⟩}=none ∧
    possibility {refusalAt 30 with finding:=⟨day 18,.unknown⟩}=none ∧
    possibility {refusalAt 30 with finding:=⟨day 18,.conflict⟩}=none ∧
    possibility (refusalAt 101)=none ∧
    possibility {refusalAt 30 with degree:=some .simple}=some 0 ∧
    possibility {refusalAt 30 with link:=false}=some 0 ∧
    possibility {refusalAt 30 with submitted:=some (day 5)}=some 0 ∧
    possibility {refusalAt 30 with submitted:=some ⟨5,1⟩}=some 30 := by
  repeat' first | apply And.intro | rfl

theorem decided :
    proposal 1 1 (some 99)=some (.adjudicated 100 99) ∧ proposal 1 1 (some 70)=none ∧
    proposal 30 30 (some 70)=some (.adjudicated 100 70) ∧ proposal 30 30 (some 69)=none ∧
    proposal 30 30 (some 100)=some (.adjudicated 100 100) ∧
    proposal 30 29 (some 70) .part=none ∧
    proposal 30 29 (some 71) .part=some (.adjudicated 100 71) ∧
    proposal 30 31 (some 70)=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Indemnify.Increase.Tax.Petition.Tests
