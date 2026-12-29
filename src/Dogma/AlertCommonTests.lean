import Dogma.AlertInformationTests
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6200000
namespace Dogma.Personal.Alert.Information.Common
open Tests (quiet options lose)
def other : Defect := ⟨2,⟨1,2⟩⟩
def answered (k : Key) (at_ := Moment.mk 2 0) (byWhom := 0) :=
  {quiet with issues:=quiet.issues++[other],told:=[⟨byWhom,2,k,2,at_⟩]}
def documented (k : Key) :=
  {quiet with proof:=[⟨79,2,⟨1,2⟩,true,false⟩],sent:=[⟨0,2,k,79,⟨2,0⟩⟩]}
theorem two :
    options (answered 22)=[(true,false),(true,true)] ∧
    options (answered 23)=options (answered 22) ∧
    possibilities (answered 22) other .unknown .unknown=[(true,true)] ∧
    possibilities (answered 23) other .unknown .unknown=[(true,true)] ∧
    lose (answered 22)=false ∧ lose (answered 23)=false ∧
    options (answered 22) .no=[] ∧ options (answered 22) .yes .no=[(true,false)] ∧
    lose (answered 24)=true ∧ lose (answered 22 ⟨2,1⟩)=true ∧
    lose (answered 22 ⟨2,0⟩ 6)=true ∧
    options (documented 23)=options (answered 22) ∧ lose (documented 24)=true ∧
    due .claim (answered 22) Against.lack=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Alert.Information.Common
