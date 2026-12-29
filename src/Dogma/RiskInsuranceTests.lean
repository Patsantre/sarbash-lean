import Dogma.RiskInsurance
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Dogma.Indemnify.Increase.Insurance.Tests
open Indemnify.Trials (day)
def file : Event := ⟨3,1,2,9,day 4,day 10⟩
def x : Part := ⟨12,22,3,2,9,day 5,day 7,day 8,true,true,.yes,.deliberate,20,20⟩
def y : Part := {x with id:=13,item:=23,degree:=.gross,caused:=30,amount:=80}
def doubt := {y with degree:=.deliberate,omitted:=.unknown}
def ask (a : Part) := amounts file [x,a]

theorem reason :
    ask y=[(20,80)] ∧ (20,80) ∈ ask doubt ∧ (50,50) ∈ ask doubt ∧
    ask {doubt with omitted:=.no}=[(20,80)] ∧
    ask {doubt with omitted:=.conflict}=[] ∧
    amounts file [{x with reasonable:=false},y]=[(0,100)] ∧
    amounts file [{x with accessible:=false},y]=[(0,100)] ∧
    amounts file [{x with caused:=9},y]=[(9,91)] ∧
    ask {y with id:=12}=[] ∧ ask {y with item:=22}=[] ∧
    ask {y with event:=8}=[] ∧ ask {y with actor:=1}=[] ∧
    ask {y with measure:=day 3}=[] ∧ ask {y with known:=day 11}=[] ∧
    ask {y with caused:=81}=[] := by decide
end Dogma.Indemnify.Increase.Insurance.Tests
