import Dogma.InjuryRestore
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000
namespace Dogma.Injury.Value.Repair.Tests
open Redress.Fault.Trials (day)
def car : Asset := ⟨3,2,1,8,42,day 1,day 2,100,70,some Redress.Cases.part⟩
def lease : Ground := .contract Redress.Cases.part
def crash : Ground := .tort 2 3 1
def repair : Action := ⟨17,23,42,3,1,8,day 3,day 4,true,.repair,20,20⟩
def more : Action := ⟨18,24,42,3,1,8,day 8,day 4,true,.proposed true,12,10⟩
def cost : Action := ⟨19,25,42,3,1,8,day 4,day 4,true,.trading,10,0⟩
def answer (es) := review car lease (day 5) es
def out (e) := answer [e]
def dispute (x : Nat) (v := Position.Scope.separate) (paid := 0) :=
  decideBill v car lease (day 5) [repair,cost] ⟨100,20,x,10⟩ paid

theorem property :
    answer []=some 30 ∧ out repair=some 30 ∧
    review car crash (day 5) [repair]=some 30 ∧
    review car (.tort 2 4 1) (day 5) [repair]=none ∧
    review {car with left:=0} crash (day 5) []=some 100 ∧
    review {car with left:=0} lease (day 5) [{repair with cost:=100,increase:=100}]=some 100 ∧
    out {repair with cost:=30,increase:=30}=some 30 ∧
    out {repair with role:=.inKind,cost:=0}=some 10 ∧
    out {repair with role:=.inKind}=none ∧ out {repair with increase:=31}=none ∧
    answer [repair,more]=some 32 ∧ answer [more,repair]=some 32 ∧
    answer [repair,{more with role:=.proposed false}]=some 30 ∧
    answer [repair,{more with linked:=false}]=some 30 := by decide

theorem items :
    out {repair with known:=day 6}=none ∧ out {repair with known:=day 2}=none ∧
    out {repair with thing:=2}=none ∧ out {repair with owner:=2}=none ∧
    out {repair with coin:=7}=none ∧ out {repair with loss:=84}=none ∧
    out {more with scheduled:=day 5}=none ∧
    answer [repair,{more with event:=17}]=none ∧
    answer [repair,{more with document:=23}]=none ∧
    answer [repair,{cost with event:=17}]=none ∧
    review {car with valued:=day 6} lease (day 5) []=none ∧
    review car lease (day 8) [repair,more]=none := by decide

theorem trade :
    dispute 60=some 60 ∧ dispute 60 .combined 15=some 45 ∧
    dispute 90=some 30 ∧ dispute 90 .combined=some 30 ∧
    dispute 95=some 30 ∧ dispute 95 .combined=some 25 ∧
    dispute 95 .combined 30=some 0 ∧
    decideBill .combined car lease (day 5) [repair] ⟨100,20,60,10⟩ 0=none ∧
    decideBill .combined car lease (day 5) [repair,cost] ⟨100,20,60,30⟩ 0=none := by decide
open Redress.Cases (part)
def matchLease (b : Bond) := review car (.contract b) (day 5) [repair,more]
def wrong := {part with basis:=.injury}
theorem ground :
    matchLease part=some 32 ∧ matchLease wrong=none ∧
    matchLease {part with deal:=8}=none ∧ matchLease {part with key:=8}=none ∧
    matchLease {part with source:=9}=none ∧
    review {car with leaseRef:=some wrong} (.contract wrong) (day 5) [repair,more]=none ∧
    review {car with leaseRef:=none} lease (day 5) [repair,more]=none ∧
    review {car with leaseRef:=none} crash (day 5) [repair,more]=some 32 := by decide
end Dogma.Injury.Value.Repair.Tests
