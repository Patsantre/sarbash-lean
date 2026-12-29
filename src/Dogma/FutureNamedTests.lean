import Dogma.FutureExclusive
import Dogma.FactoryLocalTests
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 22000
namespace Dogma.Cession.Prospect.Named.Tests
open Prospect.Trials (injury ex wait8 now group bySale)
def atSix : At := .birth ⟨11,6⟩
def note (k : Nat := 6) (r := 9) := Choice.byEntry 7 ⟨11,k⟩ ⟨11,r⟩
def matchIn (deal : Deal) (i : Nat) :=
  {injury with born:=⟨11,i⟩,right:={injury.right with b:={injury.right.b with deal:=deal,debtor:=15}}}
def name : Description := {seller:=3,ground:=some .injury}
def checks (f : At) (i := 7) (v := note 6) (p := 8) (d := name) (xs := [ex 7 18])
    (a := wait8) (num := 18) (seen:=9) :=
  (take f a d [injury,matchIn num i] injury v ⟨11,p⟩ ⟨11,seen⟩ true true xs 63).map fun z =>
    (z.atStart.date.pos,z.atStart.party,z.acquired.date.pos,z.acquired.party,z.part.acquired.b.units)
def later := some (6,3,8,6,45)

theorem timeMatters :
    checks atSix=later ∧ checks .transfer=none ∧ checks atSix 7 .one=later ∧
    checks .transfer 7 .one=none ∧ checks .transfer 7 (note 6) 8 {name with deal:=some 17}=later ∧
    checks atSix 6=none ∧ checks atSix 7 (note 7)=none ∧
    checks atSix 7 (note 6) 7=none ∧ checks atSix 7 (note 6 10)=none ∧
    checks atSix 7 (note 6 5)=none ∧ checks atSix 7 (note 6) 8 name [] wait8 17=none ∧
    checks atSix 7 (note 6) 8 name [] now=some (6,3,6,6,63) ∧
    checks atSix 7 (note 6) 8 name [] {wait8 with special:=.unspecified}=none ∧
    checks .transfer 9=later ∧ checks atSix 7 (note 6) 8 name [ex 8 18]=none ∧
    checks atSix 7 (note 6) 8 name [ex 7 63]=none ∧
    checks atSix 7 (note 6) 8 name [ex 9 18]=some (6,3,8,6,63) ∧
    checks (.birth ⟨11,5⟩)=none ∧ checks (.birth ⟨11,7⟩)=none := by
  repeat' first | apply And.intro | rfl

def car := {Factory.Tests.car 63 with time:=⟨11,6⟩}
def other := {Factory.Tests.b with time:=⟨11,7⟩}
def soldAt (f : At) (d := group) (v := note 6) (ys := [other]) :=
  (byContract .future f wait8 d (car::ys) car (.estimate 100) v
    ⟨11,8⟩ ⟨11,9⟩ true true [ex 7 18] 29).map fun z =>
      (z.acquired.date.pos,z.part.acquired.b.units,z.part.prior.b.units,z.part.acquired.b.deal)

theorem commercial :
    soldAt atSix=some (8,29,16,17) ∧ soldAt .transfer=none ∧
    soldAt .transfer bySale=some (8,29,16,17) ∧
    soldAt .transfer group .each=some (8,29,16,17) ∧
    soldAt atSix group (note 7)=none ∧
    soldAt atSix group (note 6) [{other with time:=⟨11,6⟩}]=none ∧
    soldAt atSix group (note 6) [{other with uid:=car.uid}]=none ∧
    soldAt atSix group (note 6) [{other with deal:=17}]=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Prospect.Named.Tests
