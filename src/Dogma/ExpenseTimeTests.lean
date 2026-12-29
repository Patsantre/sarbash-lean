import Dogma.ExpenseTimeRead
import Dogma.ReplacementTotalsTests

set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook.Interim
open Shares (Part Units)
open EventKeys (Unique)

namespace Tests
open InvoiceBook.Examples (order add lastPay)
open CostProof.Tests (strict)
open Actual (u)
open Pay.Tests (wire)
set_option maxHeartbeats 6500000
set_option maxRecDepth 12000

def last := {lastPay with transfer:={lastPay.transfer with time:=u 3}}
def first := wire 2 71 0 6
def future := wire 2 72 35 6
def beforeBoth := wire 1 71 0 6
def stranger := {first with paid:={first.paid with what:={first.paid.what with recipient:=9}}}
def sample (p := first) (extra := ([] : List Row)) :=
  {add (order 80) ([.refund p,.wire last] ++ extra) with assessed:=u 4}
def actual (p := first) (cs := [u 1]) (extra := ([] : List Row)) :=
  Interim.inspect strict (sample p extra) [] cs

theorem repeat3672 :
    Trace.ordered [InvoiceBook.Examples.firstPay.transfer,first.paid,last.transfer]=true ∧
    InvoiceBook.read strict sample []=[] ∧
    (actual (cs:=[])).basis=true ∧ (actual (cs:=[])).results=[] ∧
    (actual (cs:=[])).byCase=[(true,[first])] ∧
    (actual (cs:=[u 2,u 3])).results=[] ∧
    (actual first).original=sample ∧ (actual first).byCase=[(true,[])] ∧
    (actual first).results=[(true,⟨96,6,6,90,0⟩)] ∧
    (actual (cs:=[u 1,u 1])).results=(actual first).results := by
  repeat' first | apply And.intro | rfl

theorem sameHistory :
    (actual future).results=[] ∧ (actual future).byCase=[(true,[future])] ∧
    (actual future [u 1,u 3]).results=[] ∧
    (actual stranger).results=[] ∧ (actual stranger).byCase=[(true,[stranger])] ∧
    (actual beforeBoth).results=[] ∧
    (actual (wire 5 72 35 6) []).results=[(true,⟨96,6,6,90,0⟩)] ∧
    (actual (wire 2 71 33 6)).results=[] := by
  repeat' first | apply And.intro | rfl

theorem twoRefunds :
    (actual first [u 1] [.refund (wire 5 71 0 6)]).results=[(true,⟨96,12,6,90,6⟩)] ∧
    (actual first [u 1] [.refund (wire 5 71 3 6)]).results=[(true,⟨96,12,9,87,3⟩)] ∧
    (actual first [u 1] [.refund (wire 5 72 35 6)]).results=[(true,⟨96,12,12,84,0⟩)] ∧
    (actual first [u 1] [.refund first]).results=[] := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook.Interim
