import Dogma.ReceiverRoster
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Dogma.Redress.Cooperate.Receiver.Tests
open Fault.Trials (day yes no missing)
open Cooperate.Trials (delay out)
def matter : Matter := ⟨66,delay.debt,0,day 3⟩
def owner : Statement := ⟨matter,4,.fault,⟨yes,yes⟩,none⟩
def third (who : Person) (p : Fault.Finding) : Delegate :=
  ⟨who,4,day 2,some (day 5),.mandate,{owner with who:=who,acts:=⟨yes,p⟩}⟩
def inquiry (rs : List Delegate) : File := ⟨matter,owner,rs,some (day 4),some (day 8)⟩
def examine (x : File) (d:=10) (l:=out 4) :=
  (decision x delay (day d) l).map fun (p,g,b) =>
    (p,g,b.map fun (z : Bond) => (z.debtor,z.creditor,z.units))
def test (rs : List Delegate) (d:=10) := examine (inquiry rs) d
def paid := some (4,Evidence.yes,some (4,3,40))
def clear := some (4,Evidence.no,(none : Option (Nat × Nat × Nat)))
def fire : Fault.Event :=
  ⟨1,0,.external,day 2,some (day 4),yes,yes,yes,missing⟩
def risk := {owner with standard:=.risk}
def excuse (a : Statement) := examine {inquiry [] with owner:=a}

theorem who :
    test []=clear ∧ test [third 33 yes]=clear ∧
    test [third 33 missing] 7=some (4,.unknown,none) ∧
    test [third 33 missing] 8=paid ∧ test [third 33 ⟨day 9,.yes⟩]=paid ∧
    test [third 33 ⟨day 8,.yes⟩]=clear ∧ test [third 33 no]=paid ∧
    test [third 33 no,third 36 no]=paid ∧ test [third 36 no,third 33 no]=paid ∧
    test [third 33 yes,{third 36 no with role:=.law}]=paid ∧
    test [{third 33 no with role:=.act}]=paid ∧
    test [third 33 ⟨day 7,.conflict⟩,third 36 no]=some (4,.conflict,none) ∧
    examine (inquiry [third 33 no]) 10 (out 33)=some (4,.yes,none) := by
  repeat' first | apply And.intro | rfl

theorem separate :
    excuse owner=clear ∧ excuse risk=paid ∧
    excuse {risk with event:=some fire}=clear ∧
    excuse {risk with event:=some {fire with makesImpossible:=missing}}=paid ∧
    excuse {risk with event:=some {fire with obligation:=9}}=paid ∧
    excuse {risk with event:=some {fire with cause:=.funds}}=paid ∧
    excuse {risk with event:=some {fire with unavoidable:=⟨day 4,.conflict⟩}}=some (4,.conflict,none) ∧
    test [third 33 yes,third 33 yes]=none ∧
    test [{third 33 yes with byWhom:=3}]=none ∧
    test [{third 33 yes with since:=day 4}]=none ∧
    test [{third 33 yes with untilTime:=some (day 3)}]=none ∧
    test [third 3 yes]=none ∧
    excuse {owner with who:=3}=none ∧
    excuse {owner with subject:={matter with id:=67}}=none ∧
    examine {inquiry [] with known:=none}=none ∧
    examine {inquiry [] with known:=some (day 9)}=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Cooperate.Receiver.Tests
