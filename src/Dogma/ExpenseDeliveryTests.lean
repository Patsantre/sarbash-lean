import Dogma.ExpenseDeliveryTotals
import Dogma.ReplacementTotalsTests

set_option autoImplicit false
set_option maxHeartbeats 9300000
set_option maxRecDepth 20000
namespace Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook.Extras.Trial
open Repair.Actual (u)
open Repair.Tests (time)
open Rights.Tests (block)
open CostProof.Tests (strict special)
open InvoiceBook.Examples (rented rental assemble unpaid add owes outside extra one two paidB asDebt)
def carriage : Item Billing.Invoice :=
  ⟨33,8,time 5,⟨10,53,3,8,.task 1,false,1,6,true,true⟩⟩
def remitted : Wire := ⟨33,⟨43,8,u 3,⟨53,3,8,.money 1,6⟩⟩⟩
def freight (i := rented) (n := 50) (payment := true) :=
  add (assemble (i:=i)) ([.bill carriage,.charge ⟨53,74,6,0,block n 6⟩] ++
    if payment then [.wire remitted] else [])
def tool (i := rented) : Proof :=
  ⟨i,.rental 761,⟨90,8,time 6,⟨32,10,9,3,.rental 761,.yes⟩⟩⟩
def sent : Proof :=
  ⟨carriage,.freight 80,⟨91,8,time 6,⟨33,10,8,3,.freight 80,.yes⟩⟩⟩
def packet := [tool,sent]
def strictCase (p : Proof) := read .later strict freight [tool,p]
def dated (k : Nat) := {rented with time:=time k}
def testDate (k : Nat) (v : Timing) :=
  read v strict (freight (dated k)) [tool (dated k),sent]

def settle (i : Nat) :=
  add (freight (n:=40)) [CostProof.Tests.refund 4 74 40 6,CostProof.Tests.refund 5 73 i 6]
def wrong (s : Service) := {sent with act:={sent.act with what:=s}}
def changed (k : Key) := {tool with act:={tool.act with what:={tool.act.what with object:=.rental k}}}

theorem transport :
    InvoiceBook.read strict freight [Examples.useTool]=[] ∧
    read .later strict freight [tool]=[] ∧
    strictCase sent=owes 56 ∧
    read .later strict (freight (payment:=false)) packet=owes 50 ∧
    read .later asDebt (freight (payment:=false)) packet=owes 56 ∧
    read .later special {freight with liable:=.no} packet=[(false,⟨46,0,0,46,0⟩)] ∧
    read .later strict {freight with liable:=.no} packet=[(false,⟨0,0,0,0,0⟩)] ∧
    read .later strict Examples.rental [tool]=InvoiceBook.read strict Examples.rental [Examples.useTool] ∧
    read .later strict Examples.rental [tool]=owes 50 := by
  repeat' first | apply And.intro | rfl

theorem sameMinute :
    read .later strict (assemble (i:=dated 2)) [tool (dated 2)]=[] ∧
    read .atStart strict (assemble (i:=dated 2)) [tool (dated 2)]=owes 50 ∧
    testDate 1 .atStart=[] ∧ testDate 2 .later=[] ∧ testDate 2 .atStart=owes 56 ∧
    testDate 3 .later=owes 56 ∧ testDate 3 .atStart=owes 56 := by
  repeat' first | apply And.intro | rfl

theorem oneFact :
    read .later strict freight [changed 762,sent]=[] ∧
    strictCase (wrong {sent.act.what with supplier:=6})=[] ∧
    strictCase (wrong {sent.act.what with forWhom:=6})=[] ∧
    strictCase (wrong {sent.act.what with invoice:=32})=[] ∧
    strictCase (wrong {sent.act.what with job:=44})=[] ∧
    strictCase (wrong {sent.act.what with accepted:=.unknown})=[] ∧
    strictCase (wrong {sent.act.what with object:=.rental 80})=[] ∧
    strictCase (wrong {sent.act.what with object:=.freight 81})=[] ∧
    strictCase {sent with act:={sent.act with uid:=43}}=[] ∧
    strictCase {sent with act:={sent.act with uid:=90}}=[] ∧
    strictCase {sent with act:={sent.act with time:=time 4}}=[] ∧
    strictCase {sent with act:={sent.act with time:=u 2}}=[] ∧
    read .later strict freight [tool,sent,{sent with act:={sent.act with uid:=93}}]=[] := by
  repeat' first | apply And.intro | rfl

theorem onceOnly :
    read .later strict (freight (n:=40)) packet=owes 50 ∧
    read .later strict (settle 40) packet=[(true,⟨50,12,6,44,6⟩)] ∧
    read .later strict (settle 44) packet=[(true,⟨50,12,10,40,2⟩)] ∧
    read .later strict (settle 45) packet=[] := by
  repeat' first | apply And.intro | rfl

theorem possible :
    Proven .later strict freight packet ∧
    (∃ p∈packet, Confirms freight carriage p ∧ p.act.uid ∉ freight.events) := by
  have h : (true,Pay.Result.mk 56 0 0 56 0) ∈ read .later strict freight packet := by
    rw [show read .later strict freight packet = owes 56 from transport.2.2.1]
    exact List.mem_cons_self ..
  exact ⟨((reads ..).mp h).1,service h carriage (by decide) rfl⟩

end Dogma.Redress.Replacement.Repair.CostProof.InvoiceBook.Extras.Trial
