import Dogma.BeyondLife
set_option autoImplicit false
namespace Dogma.Faith.Interval.Tests

def create : Item Key := ⟨1,7,⟨4,2⟩,9⟩
def close : Item Key := ⟨2,7,⟨4,5⟩,9⟩
def atTime (n : Nat) (change := false) : File :=
  ⟨examplePart,9,some create,some close,⟨3,7,⟨4,n⟩,⟨9,10,20,change⟩⟩,true⟩

theorem stages :
    assess (atTime 1) = some ⟨.forming,false,true,true,true⟩ ∧
    assess (atTime 2) = some ⟨.performing,true,true,true,true⟩ ∧
    assess (atTime 3 true) = some ⟨.varying,true,true,false,true⟩ ∧
    assess (atTime 4) = some ⟨.performing,true,true,true,true⟩ ∧
    assess (atTime 5) = some ⟨.windingUp,false,true,true,true⟩ ∧
    assess (atTime 6) = assess (atTime 5) ∧
    assess {atTime 6 with stop:=none} = assess (atTime 4) ∧
    assess {atTime 6 with start:=none,stop:=none} = assess (atTime 1) ∧
    duty examplePart narrower .forming 10 20 .general = true ∧
    duty examplePart narrower .forming 10 20 .regard = false := by decide

theorem errors :
    assess {atTime 6 with stop:=some {close with deal:=8}} = none ∧
    assess {atTime 6 with stop:=some {close with what:=8}} = none ∧
    assess {atTime 6 with stop:=some {close with time:=⟨4,1⟩}} = none ∧
    assess {atTime 6 with stop:=some {close with uid:=1}} = none ∧
    assess {atTime 4 with stop:=some {close with uid:=1}} = assess (atTime 4) ∧
    assess {atTime 6 with key:=8} = none ∧
    assess {atTime 1 with complete:=false} = none ∧
    assess {atTime 6 with start:=none} = none ∧
    assess (atTime 1 true) = none ∧ assess (atTime 5 true) = none := by decide

theorem beyond :
    let c := {examplePart with field:=.otherCivil}
    let r := {writer with analogous:=true}
    duty c writer .forming 10 20 .general=true ∧
    duty c writer .forming 10 20 .inform=false ∧
    duty c r .forming 10 20 .inform=true ∧
    duty c r .forming 20 10 .assist=true ∧
    duty c r .forming 20 30 .assist=false ∧
    duty {c with field:=.outside} r .forming 20 10 .general=false := by decide
end Dogma.Faith.Interval.Tests
