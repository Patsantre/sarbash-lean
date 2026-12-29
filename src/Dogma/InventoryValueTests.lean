import Dogma.InventoryValue
set_option autoImplicit false
namespace Dogma.InventoryValue.Tests
open CommonFrame

def relation (o : Object) (m : Mode := .doAct) : Relation :=
  ⟨⟨⟨⟨2,[]⟩,⟨5,[]⟩,.another⟩,91,40,19,.agreement,o,30⟩,m⟩

def see (o : Object) (d : Description) :=
  examine (relation o) ⟨5,2,.doAct,o,30⟩ 8 d

theorem money :
    see (.money 8) (.money (some true))=some (.named .things) ∧
    see (.money 8) (.money (some false))=some (.named .property) ∧
    see (.money 8) (.money none)=some .incomplete ∧
    see (.money 7) (.money (some false))=none := by decide

theorem paper :
    see (.thing 8) (.security (some true))=some (.named .things) ∧
    see (.right 8) (.security (some false))=some (.named .property) ∧
    see (.thing 8) (.security (some false))=none ∧
    see (.other 8) (.security none)=some .incomplete := by decide

theorem creation :
    see (.work 8) .product=some (.named .workOrService) ∧
    see (.service 8) .service=some (.named .workOrService) ∧
    see (.thing 8) .chattel=some (.named .things) ∧
    see (.right 8) .assetRight=some (.named .property) ∧
    see (.other 8) (.intellectual (some true))=some (.named .intellectual) ∧
    see (.other 8) (.intellectual none)=some .incomplete ∧
    see (.other 8) (.intellectual (some false))=some .beyond ∧
    see (.other 8) (.identifier (some true))=some (.named .intellectual) ∧
    see (.other 8) (.identifier (some false))=some .beyond ∧
    see (.right 8) (.intellectual (some true))=none := by decide

theorem openList :
    see (.contribution 8) .venture=some .beyond ∧
    see (.other 8) .unlisted=some .beyond ∧
    see (.other 8) .otherProperty=some (.named .property) ∧
    examine (relation (.thing 8)) ⟨6,2,.doAct,.thing 8,30⟩ 8 .chattel=none ∧
    describes (relation (.thing 8) .abstain) ⟨5,2,.abstain,.thing 8,30⟩=true ∧
    examine (relation (.thing 8) .abstain) ⟨5,2,.abstain,.thing 8,30⟩ 8 .chattel=none := by
  decide

theorem shop :
    ∃ a x, describes a x=true ∧ ∀ y k d, examine a y k d=none :=
  ⟨store ⟨1,2,3,4,5,6,7,8,9⟩,_,benefit ⟨1,2,3,4,5,6,7,8,9⟩ (by decide)⟩

end Dogma.InventoryValue.Tests
