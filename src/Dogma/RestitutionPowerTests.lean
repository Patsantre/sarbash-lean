import Dogma.RestitutionPower
set_option autoImplicit false
namespace Dogma.One.History.Power.Tests
open Priority
def file : File := ⟨7,Gain.right,some true,some Gain.right⟩
def atPact : Moment := ⟨2,1⟩
def late : Moment := ⟨5,1⟩
def terms (a : Accord) := {pact with what:={pact.what with accord:=a}}
def change (x : Accord) :=
  let a := terms x
  (suitable file atPact gap a,assent file atPact gap a,
   decision file late gap [a] 4 ⟨4,inLieu⟩)
def trial (o : Object) (t : Moment) :=
  let a := Trial.accord o
  let r := Trial.delivery o t
  (decision file t gap [a] 4 ⟨4,r⟩,Substitute.ends (Gain.restore Gain.right) (asEpisode a r) t)

theorem gate :
    source file atPact=true ∧ source {file with returnOrder:=none} atPact=false ∧
    source {file with returnOrder:=some Gain.left} atPact=false ∧
    source {file with invalid:=none} atPact=false ∧ source {file with invalid:=some false} atPact=false ∧
    consult file atPact .substitution gap=some (Gain.restore Gain.right,
      .consider (.reached .obligation (.resolved ⟨409,0⟩))) ∧
    suitable file atPact {gap with otherLaw:=.unknown} pact=false ∧
    suitable file atPact {gap with specific:=.excluded} pact=false ∧
    suitable file atPact {gap with clashWithNature:=true} pact=false ∧
    suitable file atPact gap {pact with deal:=18}=false ∧
    suitable file atPact gap (terms {agreement with size:=0})=false := by
  repeat' first | apply And.intro | rfl

theorem conditions :
    change agreement=(true,true,.assessed (.ended late)) ∧
    change {agreement with given:=false}=(true,false,.assessed .different) ∧
    change {agreement with harmsOthers:=true}=(false,false,.assessed .protectedInterest) ∧
    change {agreement with harmsPublic:=true}=(false,false,.assessed .protectedInterest) ∧
    decision file atPact gap [pact] 4 ⟨4,inLieu⟩=.assessed .noTransfer ∧
    decision file late gap [pact,Register.rival] 55 ⟨4,inLieu⟩=.assessed .noTransfer ∧
    decision file late gap [pact,Register.rival] 4 ⟨4,inLieu⟩=.assessed (.ended late) := by
  repeat' first | apply And.intro | rfl

theorem recurrence :
    trial (.thing 3) atPact=(.assessed (.ended atPact),true) ∧
    trial (.thing 3) late=(.assessed (.ended late),true) ∧
    trial (.money 2) atPact=(.assessed (.ended atPact),true) ∧
    trial (.service 3) late=(.assessed .otherProperty,false) ∧
    trial (.right 3) late=(.assessed .otherProperty,false) ∧
    decision {file with invalid:=none} late gap [pact] 4 ⟨4,inLieu⟩=.noSource := by
  repeat' first | apply And.intro | rfl

end Dogma.One.History.Power.Tests
