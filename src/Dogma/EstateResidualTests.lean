import Dogma.EstateResidualPaid
import Dogma.EstateListTests
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 22000
namespace Dogma.Personal.Transfer.Heirs.Residual.Tests
open Single.Tests (atStart atEnd cash rates)
open Dogma.Personal.Transfer.Heirs.Tests (x c file)
def first : Item Delivery := ⟨91,11,⟨1,1⟩,⟨7,0,1,.money 1,1⟩⟩
def earlier : Item Delivery := ⟨90,11,⟨1,0⟩,⟨7,0,1,.money 1,29⟩⟩
def small := file 2 7
def large := file 55 2
def request (f : File) (ps:=[first]) (n:=49) (i:=c) :=
  (openCase i {x with due:=n} atStart f ps).map Promise.Suit.qty
def eight := {c with guaranty:={c.guaranty with totalPaymentLimit:=some 8}}
def collect (g : File) (n : Nat) (ps:=[first]) (e:=cash n) :=
  (payment c {x with due:=49} rates atStart atEnd e g ps).map fun y =>
    (y.2.held,y.2.successor.units,y.1.excessP,estate g)
theorem amounts :
    request small=some 49 ∧ request large=some 49 ∧ request (file 0 0)=some 49 ∧
    request {large with rows:=large.rows.reverse}=some 49 ∧
    request small [first] 49 eight=some 8 ∧
    request small [first] 49 {eight with spent:=3}=some 5 ∧
    request small [] 50=some 50 ∧ request small [earlier,first] 20=some 20 ∧
    request large [earlier,first] 20=some 20 ∧
    request small [first,{earlier with time:=⟨3,3⟩}]=some 49 ∧
    collect small 50=some (0,49,1,9) ∧ collect large 50=some (0,49,1,57) ∧
    collect small 23=some (26,23,0,9) := by
  repeat' first | apply And.intro | rfl

theorem errors :
    request small []=none ∧ request small [first] 50=none ∧
    request small [first,first] 48=none ∧
    request small [{first with time:=⟨0,0⟩}]=none ∧
    request small [{first with time:=⟨1,2⟩}]=none ∧
    request small [{first with time:=⟨2,0⟩}]=none ∧
    request small [{first with what:={first.what with recipient:=4}}]=none ∧
    request small [{first with what:={first.what with giver:=4}}]=none ∧
    request small [{first with deal:=22}]=none ∧
    request {small with complete:=.unknown}=none ∧
    request {small with verifiedTotal:=10}=none ∧
    collect small 23 [first] {cash 23 with uid:=91}=none ∧
    collect small 23 [first,{earlier with time:=⟨3,3⟩}]=none ∧
    collect small 23 [first,{earlier with time:=⟨3,4⟩}]=some (26,23,0,9) := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.Heirs.Residual.Tests
