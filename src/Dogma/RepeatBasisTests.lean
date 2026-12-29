import Dogma.RepeatBasis
import Dogma.ImmediateUnknown
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 22000
namespace Dogma.Repeat.Immediate.Grounds.Checks
open SeriesLink.Samples

def readAt (o : Option Bool) (v := Test.literal) (k := false)
    (av := Dogma.Evidence.yes) (amt := 1) :=
  let i := unresolved o
  let z := {i with base:={i.base with awareness:=fun _ => some ⟨1,0,⟨some false,some k⟩⟩}}
  (compare z {Check.request with preventable:=av} at80 ⟨.delivery,v⟩).toOption.map fun a =>
    a.2.2.map fun y => (y.original,y.shared,y.separate,backGate y amt)

def different := (Rights.mk false false,Proof.excluded,Proof.shown,false)
def agree := (Rights.mk true true,Proof.shown,Proof.shown,true)
def noRegress := (Rights.mk false false,Proof.excluded,Proof.excluded,false)
theorem limits :
    readAt none=some [different,agree] ∧
    readAt (some false)=some [different] ∧
    readAt (some true)=some [agree] ∧
    readAt (some true) .literal false .yes 0=some [(⟨true,true⟩,.shown,.shown,false)] ∧
    readAt (some false) .unaware true=some [noRegress] ∧
    readAt (some false) .unaware false=some [different] ∧
    readAt (some false) .causal false .no=some [noRegress] ∧
    readAt (some false) .causal false .yes=some [different] := by
  repeat' first | apply And.intro | rfl

end Dogma.Repeat.Immediate.Grounds.Checks
