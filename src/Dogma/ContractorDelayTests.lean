import Dogma.ContractorDelay
set_option autoImplicit false
namespace Dogma.Optional.Contractor.Delay
open Redress

def due : Moment := ⟨10,0⟩
def harm : Loss := ⟨82,17,17,20,10,⟨11,1⟩,true,1,30⟩
def old := {pay 8 with time:=⟨9,1⟩}
def last := {pay 22 with uid:=6,time:=⟨12,5⟩}
def ask (xs : Payments) (x := harm) (b := actual) (d := due) :=
  book d b checkAt x true xs

theorem repairAndPay :
    primary true repair 0=true ∧ primary true repair 1=false ∧
    primary false repair 0=false ∧ primary true again 0=false ∧
    complete contract choice checkAt actual=some true ∧
    Time.reply .deadline faulty choice checkAt (history actual)=.replacementDone ∧
    unpaid [old]=some 22 ∧ ask [old]=some ⟨0,30,0⟩ ∧
    ask [pay 8]=some ⟨8,22,0⟩ ∧
    ask [pay 8,last]=some ⟨30,0,0⟩ ∧
    ask [pay 8,{last with what:={last.what with units:=25}}]=some ⟨30,0,3⟩ ∧
    ask [old,pay 8]=none ∧ ask [{old with uid:=3}]=none ∧
    ask [pay 8] {harm with linked:=false}=none ∧
    ask [pay 8] {harm with victim:=30}=none ∧
    ask [pay 8] {harm with atTime:=due}=none ∧
    ask [pay 8] harm (offer 1 1 0)=none ∧
    ask [pay 8] {harm with atTime:=⟨12,3⟩} actual ⟨12,2⟩=none ∧
    demand (missed due) checkAt harm true [pay 8]=some 22 ∧
    demand (missed due) checkAt harm true [old]=some 30 := by
  repeat' first | apply And.intro | rfl

end Dogma.Optional.Contractor.Delay
