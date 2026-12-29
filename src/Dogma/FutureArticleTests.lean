import Dogma.FutureSelection
import Dogma.FutureNamedTests
set_option autoImplicit false
set_option synthInstance.maxSize 4200
set_option maxHeartbeats 11800000
set_option maxRecDepth 22400
namespace Dogma.Cession.Prospect.Named.General.Tests
open Prospect.Trials (injury ex wait8 now)
open Named.Tests (atSix name matchIn note)
def objectOf (x : Sale) (o : Object) := {x with right:={x.right with b:={x.right.b with object:=o}}}
def articles := objectOf injury (.thing 91)
def laterOn := objectOf (matchIn 18 7) (.thing 91)
def restraint := {articles with right:={articles.right with b:={articles.right.b with conduct:=.abstain}}}
def tendered (t n : Nat) (o := Object.thing 91) :=
  let e := ex t n
  {e with what:={e.what with object:=o}}
def raw (f := atSix) (z := Form.intact) (n := 63) (ps : Live.Payments := [])
    (x := articles) (a := wait8) (v := note 6) (d := name) (t := 8) (c := true)
    (ys := [laterOn]) :=
  (transfer f a d (x::ys) x v ⟨11,t⟩ ⟨11,9⟩ true c ps z n).map fun u =>
    (u.atStart.party,u.atStart.date.pos,u.acquired.party,u.acquired.date.pos,
      u.part.acquired.b.object,u.part.acquired.b.units,u.part.prior.b.units)

def divisible := Form.divisible articles.right .yes

def intact := some (3,6,6,8,Object.thing 91,63,0)
def intactNow := some (3,6,6,6,Object.thing 91,63,0)
def personal := {articles with right:={articles.right with char:=.otherInseparable}}

theorem material :
    raw atSix=intact ∧ raw .transfer=none ∧
    raw atSix .intact 63 [] restraint=intact ∧
    raw atSix .intact 63 [] articles now=intactNow ∧
    raw atSix .intact 63 [] articles wait8 (note 7)=none ∧
    raw atSix .intact 63 [] articles wait8 (note 6) name 7=none ∧
    raw atSix .intact 63 [] articles wait8 (note 6) name 8 false=none ∧
    raw atSix .intact 63 [] personal=none ∧
    raw atSix .intact 63 [] articles {wait8 with special:=.unspecified}=none ∧
    raw atSix .intact 63 [] articles wait8 (note 6) {name with object:=some (.thing 92)}=none ∧
    raw atSix .intact 63 [] articles wait8 (note 6) {name with seller:=4}=none ∧
    raw atSix .intact 63 [] articles wait8 (note 6) {name with ground:=some .agreement}=none ∧
    raw .transfer .intact 63 [] articles wait8 (note 6) {name with deal:=some 17}=intact ∧
    raw atSix .money=none ∧ raw atSix .intact 33=none ∧
    raw atSix .intact 63 [tendered 7 1]=none := by decide

theorem multiples :
    raw atSix divisible 33 [tendered 7 12]=some (3,6,6,8,.thing 91,33,18) ∧
    raw atSix divisible 33 [tendered 7 60]=some (3,6,6,8,.thing 91,3,0) ∧
    raw atSix divisible 33 [tendered 7 63]=none ∧
    raw atSix divisible 33 [tendered 7 2 (.thing 92)]=none ∧
    raw atSix divisible 33 [tendered 6 1]=none ∧
    raw atSix divisible 33 [tendered 8 1]=none ∧
    raw atSix divisible 33 [tendered 9 3]=some (3,6,6,8,.thing 91,33,30) ∧
    raw atSix divisible 33 [tendered 7 1,tendered 9 1]=none ∧
    raw atSix (.divisible articles.right .unknown) 33=none ∧
    raw atSix (.divisible laterOn.right .yes) 33=none ∧
    raw atSix (.divisible restraint.right .yes) 33 [] restraint=none ∧
    raw atSix .money 33 [ex 7 12] injury=some (3,6,6,8,.money 1,33,18) ∧
    raw atSix .money 33 [ex 7 60] injury=some (3,6,6,8,.money 1,3,0) := by decide
end Dogma.Cession.Prospect.Named.General.Tests
