import Dogma.BankPair
import Dogma.BankSwitchTests
set_option autoImplicit false
namespace Dogma.Venue.Bank.Path.Tests
open Maintenance.Periods (visible)

def order : Item Order := ⟨51,17,⟨2,2⟩,⟨h.claim,a,100,[300]⟩⟩
def row (n : Nat) (t : Moment) (i k : Nat) : Item Row :=
  ⟨n,17,t,⟨order,1,{posting with toBank:=i,toAccount:=k}⟩⟩
def mid := row 52 ⟨2,3⟩ 300 120
def main := row 53 ⟨3,1⟩ 100 110
def personal := row 54 ⟨4,1⟩ 100 120
def endDay : Moment := ⟨5,1⟩
def record (rs : List (Item Row)) : File := ⟨h,order,some endDay,rs⟩
def path := record [mid,main,personal]
def state (f : File) (t : Moment) :=
  (inspect f t).map (fun z => (credit .bankEntry z,credit .clientEntry z))

theorem arrival :
    state path ⟨2,1⟩=none ∧ state path ⟨2,2⟩=some (0,0) ∧
    state path ⟨2,3⟩=some (0,0) ∧ inspect path ⟨3,1⟩=some (.institution main) ∧
    state (record [mid,main]) endDay=some (100,0) ∧
    state path ⟨4,0⟩=some (100,0) ∧ state path ⟨4,1⟩=some (100,100) ∧
    state path ⟨5,2⟩=none ∧ state {path with closedThrough:=none} endDay=none ∧
    visible .bankEntry h a (paired main personal) ⟨3,1⟩=some 100 ∧
    visible .clientEntry h a (paired main personal) ⟨3,1⟩=some 0 := by decide

def checkEntry (p : Posting) :=
  inspect (record [{main with what:={main.what with entry:=p}}]) endDay

theorem identity :
    checkEntry posting=some (.institution main) ∧
    checkEntry {posting with claim:=8}=none ∧ checkEntry {posting with payer:=11}=none ∧
    checkEntry {posting with beneficiary:=21}=none ∧ checkEntry {posting with amount:=99}=none ∧
    checkEntry {posting with toBank:=101}=none ∧ checkEntry {posting with toAccount:=120}=none ∧
    inspect (record [{main with what:={main.what with currency:=2}}]) endDay=none ∧
    inspect (record [{main with what:={main.what with instruction:={order with uid:=50}}}]) endDay=none ∧
    inspect (record [{main with deal:=18}]) endDay=none := by decide

theorem integrity :
    inspect (record [main,mid]) endDay=none ∧ inspect (record [personal]) endDay=none ∧
    inspect (record [main,{personal with time:=main.time}]) endDay=none ∧
    inspect (record [main,{personal with uid:=main.uid}]) endDay=none ∧
    inspect (record [{main with uid:=order.uid}]) endDay=none ∧
    inspect (record [main,{main with uid:=54,time:=⟨4,1⟩}]) endDay=none ∧
    inspect (record [main,personal,row 55 ⟨4,2⟩ 100 120]) endDay=none ∧
    inspect {path with c:=via [a,{a with bankAccount:=120,clientAccount:=130}]} endDay=none ∧
    inspect {path with c:=via [a,{b with bankAccount:=120}]} endDay=some (.customer main personal)
    := by decide

end Dogma.Venue.Bank.Path.Tests
