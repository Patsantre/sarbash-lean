import Dogma.PledgeOneReply
set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 13000
namespace Dogma.Personal.Transfer.Collateral.Damage.Reliance

namespace Sample
def expected (n : Nat) : Expectation := ⟨100,2,7,11,9,⟨1,1⟩,⟨2,1⟩,n⟩
def deed : Release := ⟨7,11,9,1,3,⟨1,3⟩,true,true,true,.no⟩
def agreement (r : Term) : Amendment Term :=
  ⟨100,0,1,2,7,11,9,⟨1,1⟩,⟨1,2⟩,true,true,true,true,r⟩
def ended := Trial.lost 10 5 10 10 5
def damage :=
  let z := Trial.lease 7
  {z with facts:={z.facts with old:=⟨10,5⟩}}
def status (i : Input) (v : Bool) :=
  let f := i.file.payment
  {i with facts:={i.facts with citizen:=v},file:={i.file with payment:={f with i:={f.i with citizen:=v}}}}
def citizen (i : Input) := status i true
def showBoth (i : Input) (e : Expectation) (m := Measure.shortfall)
    (a : Option (Amendment Term) := none) (l := Lost.law) :=
  (review .start l i e a m).map fun z =>
    (z.1.previous.before.toNew,z.1.previous.after.toNew,z.1.byLaw,z.1.reduction,z.1.payable,
      z.2.byLaw,z.2.reduction,z.2.payable)
def sale (t : Term) := some (agreement t)
def fromTerm (i : Input) (t : Term) (l := Lost.law) :=
  (review .start l i (expected 3) (sale t) .shortfall).map
    fun z => (z.1.applies,z.1.byLaw,z.1.reduction,z.1.payable)

theorem loss :
    showBoth ended (expected 3)=[(5,0,3,some 3,some 2,3,some 3,some 2)] ∧
    showBoth ended (expected 3) .damage=showBoth ended (expected 3) .shortfall ∧
    showBoth damage (expected 3) .shortfall=[(5,2,1,some 1,some 4,1,some 1,some 4)] ∧
    showBoth damage (expected 3) .damage=[(5,2,3,some 3,some 2,3,some 3,some 2)] ∧
    showBoth damage (expected 5) .damage=showBoth damage (expected 5) .shortfall ∧
    showBoth ended (expected 0)=[(5,0,0,some 0,some 5,0,some 0,some 5)] ∧
    showBoth ended {expected 3 with security:=70}=[] ∧
    showBoth ended {expected 3 with holder:=3}=[] ∧
    showBoth ended {expected 3 with forDate:=⟨1,2⟩}=[] ∧
    showBoth ended {expected 3 with confirmed:=⟨2,2⟩}=[] ∧
    willing 5 3 2=true ∧ willing 5 0 2=false ∧ willing 5 0 5=true := by
  repeat' first | apply And.intro | rfl

theorem parties :
    disposal .start ended deed=true ∧ disposal .start ended {deed with surety:=.yes}=true ∧
    disposal .start ended {deed with surety:=.unknown}=true ∧
    disposal .start ended {deed with assentOwner:=false}=false ∧
    disposal .start ended {deed with owner:=2}=false ∧
    disposal .start ended {deed with collateral:=8}=false ∧
    disposal .start ended {deed with when_:=⟨1,2⟩}=false ∧
    disposal .start damage deed=false ∧
    effect Lost.law ended.facts (some {agreement .unchanged with suretyAccepts:=false})=.ordinary ∧
    effect Lost.law ended.facts (some {agreement .unchanged with surety:=4})=.ordinary ∧
    effect Lost.law ended.facts (some {agreement .unchanged with effective:=⟨1,3⟩})=.ordinary := by
  repeat' first | apply And.intro | rfl

theorem clauses :
    fromTerm ended .unchanged=[(.agreed .unchanged,3,some 0,some 5)] ∧
    fromTerm ended (.cap 1)=[(.agreed (.cap 1),3,some 1,some 4)] ∧
    fromTerm ended (.separate 22)=[(.agreed (.separate 22),3,none,none)] ∧
    fromTerm (citizen ended) (.cap 1)=[(.void,3,some 3,some 2)] ∧
    fromTerm (citizen ended) (.separate 22)=[(.void,3,some 3,some 2)] ∧
    fromTerm (citizen damage) .unchanged=[(.void,1,some 1,some 4)] ∧
    fromTerm (citizen damage) .unchanged ⟨true,false⟩=[(.agreed .unchanged,1,some 0,some 5)] := by
  repeat' first | apply And.intro | rfl
def priceDrop :=
  citizen {damage with facts:={damage.facts with event:=.market,affectedByK:=false}}

theorem market :
    Lost.live Lost.law priceDrop.facts=false ∧
    fromTerm priceDrop (.separate 17)=[(.ordinary,0,some 0,some 5)] ∧
    fromTerm priceDrop (.separate 17) ⟨true,false⟩=[(.ordinary,0,some 0,some 5)] ∧
    fromTerm (status priceDrop false) (.cap 1)=
      [(.ordinary,0,some 0,some 5)] ∧
    fromTerm (citizen damage) (.separate 17)=[(.void,1,some 1,some 4)] ∧
    fromTerm (citizen damage) (.separate 17) ⟨true,false⟩=
      [(.agreed (.separate 17),1,none,none)] := by
  repeat' first | apply And.intro | rfl
end Sample
end Dogma.Personal.Transfer.Collateral.Damage.Reliance
