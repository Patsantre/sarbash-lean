import Dogma.UtilityArrears
import Dogma.UtilityProtectionTrials
set_option autoImplicit false
namespace Dogma.Exchange.Restriction.Supply.Arrears.Tests
open Supply.Trials
def ab := {price 10 with debtor:=11,creditor:=21}
def ba := {goods 10 with debtor:=21,creditor:=11,object:=.service 58}
def p : Order := {station with
  pair:=⟨ab,ba,true⟩,due:=⟨5,0⟩,today:=⟨7,0⟩,
  entries:=[sent ab 4 20 ⟨4,0⟩,sent ab 6 21 ⟨7,1⟩],
  site:={station.site with owner:=11,consumers:=[32,33]}}
def hold : Act := ⟨true,false⟩
def leave : Act := ⟨false,true⟩
def rule (a : Act) : Rule := ⟨.water,⟨7,0⟩,⟨8,0⟩,a⟩
def laws := [rule hold,rule leave]
def prior : Obstacle := ⟨6,10,⟨false,false⟩⟩
theorem left :
    options p laws = [] ∧ cost p = 4 ∧
    assess p laws = [⟨6,10,hold⟩,⟨6,10,leave⟩] ∧
    assess {p with today:=⟨7,1⟩} laws = [] ∧
    assess {p with today:=p.due} laws = [] ∧
    overTime p ⟨6,1⟩ ⟨7,0⟩ laws = [(prior,⟨6,10,hold⟩),(prior,⟨6,10,leave⟩)] ∧
    overTime p ⟨6,1⟩ ⟨7,1⟩ laws = [] := by
  repeat' first | apply And.intro | rfl

def three := {p with entries:=[sent ab 4 20 ⟨4,0⟩,sent ba 3 23 ⟨6,1⟩]}
theorem suppliedPart :
    assess three laws = [⟨6,7,hold⟩,⟨6,7,leave⟩] ∧
    overTime three ⟨7,0⟩ ⟨7,1⟩ laws =
      [(⟨6,7,hold⟩,⟨6,7,hold⟩),(⟨6,7,leave⟩,⟨6,7,leave⟩)] ∧
    assess {three with today:=⟨8,0⟩} [rule hold] = [⟨6,7,⟨false,false⟩⟩] ∧
    assess {p with entries:=[sent {ab with creditor:=22} 4 20 ⟨4,0⟩]} [rule hold] = [⟨10,10,hold⟩] ∧
    assess {p with site:={p.site with owner:=12}} laws = [] ∧
    assess {p with entries:=[sent ab 4 20 ⟨4,0⟩,sent ba 3 20 ⟨6,1⟩]} laws = [] ∧
    assess {p with complete:=false} laws = [] ∧
    assess p [] = [] := by
  repeat' first | apply And.intro | rfl
end Dogma.Exchange.Restriction.Supply.Arrears.Tests
