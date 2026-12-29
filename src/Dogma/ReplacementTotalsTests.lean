import Dogma.CostProofTests
import Dogma.ReplacementTotals
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
namespace Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook.Examples
open Actual (u)
open Dogma.Redress.Replacement.Repair.Tests (time)
open Rights.Tests (block)
open Pay.Tests (wire)
open CostProof.Tests (strict)

def dossier (rs : List Row) : File :=
  ⟨Billing.Tests.s, Actual.result Dogma.Redress.Replacement.Repair.Tests.own, .finishWork, u 3, u 6, .yes, rs⟩
def first : Item Billing.Invoice :=
  ⟨31,8,time 3,⟨10,51,3,6,.task 1,true,1,17,true,true⟩⟩
def second : Item Billing.Invoice :=
  ⟨32,8,time 4,⟨10,52,3,9,.task 1,true,1,23,true,true⟩⟩
def one : Charge := ⟨51,71,17,0,block 0 17⟩
def two : Charge := ⟨52,72,23,0,block 17 23⟩
def paidA : Wire := ⟨31,⟨41,8,u 1,⟨51,3,6,.money 1,17⟩⟩⟩
def paidB : Wire := ⟨32,⟨42,8,u 2,⟨52,3,9,.money 1,23⟩⟩⟩
def outside (k n : Nat) : Rights.Another :=
  ⟨⟨73,4,7,3,2,u 0,true,1,n⟩,block k n⟩
def extra := outside 40 10
def documents (loss := extra) (i := second) (a := one) (b := two) :=
  [Row.bill first,.charge a,.wire paidA,.bill i,.charge b,.loss loss]
def assemble (loss := extra) (i := second) (a := one) (b := two) (p := paidB) :=
  dossier (documents loss i a b ++ [.wire p])
def main := assemble
def review := CostProof.answers strict
def owes (n : Nat) := [(true,Pay.Result.mk n 0 0 n 0)]
def asDebt : Reading := {strict with view := .binding}
def add (x : File) (ys : List Row) := {x with rows := x.rows ++ ys}

def rented := {second with what := {second.what with materials := false}}
def useTool : Use := ⟨rented,761,3,time 6⟩
def unpaid := dossier (documents (i := rented))
def rental := assemble (i := rented)
theorem tools :
    review rental = [] ∧ read strict rental [] = [] ∧
    read strict rental [useTool] = owes 50 ∧ read strict unpaid [useTool] = owes 27 ∧
    read asDebt unpaid [useTool] = owes 50 ∧
    read strict rental [{useTool with user := 9}] = [] ∧
    read strict rental [{useTool with during := u 1}] = [] ∧
    read strict rental [{useTool with original := second}] = [] ∧
    read strict rental [useTool,useTool] = [] ∧
    read strict main [] = owes 50 ∧ read strict main [useTool] = [] := by
  repeat' first | apply And.intro | rfl

def instalment (id key n pos : Nat) : Item Billing.Invoice :=
  ⟨id,8,time pos,⟨10,key,3,5,.task 1,false,1,n,true,true⟩⟩
def split35 := instalment 31 51 35 3
def split45 := instalment 32 52 45 4

def firstPay : Wire := ⟨31,⟨41,8,u 1,⟨51,3,5,.money 1,35⟩⟩⟩
def lastPay : Wire := ⟨32,⟨42,8,u 2,⟨52,3,5,.money 1,45⟩⟩⟩
def order (k := 80) (i := split45) : File :=
  ⟨Billing.Tests.k,Actual.z,.finishWork,u 3,u 6,.yes,
   [.bill split35,.bill i,.charge ⟨51,71,35,0,block 0 35⟩,
    .charge ⟨52,72,45,0,block 35 45⟩,.loss (outside k 16),.wire firstPay]⟩
def hire (k := 80) := add (order k) [.wire lastPay]
theorem totalPrice :
    review (hire 80) = [] ∧ read strict (hire 80) [] = owes 96 ∧
    read strict (hire 74) [] = owes 90 ∧
    read strict (order 80) [] = owes 51 ∧ read asDebt (order 80) [] = owes 96 ∧
    read strict (order 80 (instalment 32 52 46 4)) [] = [] ∧
    read strict (order 80 (instalment 32 52 44 4)) [] = [] ∧
    read strict (order 80 {split45 with what := {split45.what with supplier := 9}}) [] = [] ∧
    read strict (add (hire 80) [.bill split45]) [] = [] ∧
    read strict (add (hire 80) [.wire lastPay]) [] = [] := by
  repeat' first | apply And.intro | rfl

def settled (p : Pay.Applied) := add (hire 74) [.refund (wire 4 72 74 6),.refund p]

theorem oneLoss :
    read strict (settled (wire 5 73 74 6)) [] = [(true,⟨90,12,6,84,6⟩)] ∧
    read strict (settled (wire 5 73 80 6)) [] = [(true,⟨90,12,12,78,0⟩)] ∧
    read strict (settled (wire 5 71 74 6)) [] = [] := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook.Examples
