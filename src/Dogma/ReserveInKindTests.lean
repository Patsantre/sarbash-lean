import Dogma.ReserveInKind
import Dogma.ReserveStepTests
set_option autoImplicit false
set_option maxHeartbeats 5100000
namespace Dogma.Reserve.InKind.Example
open Reserve.Tests (substituted)
open Steps.Example (release give act conditions)
def date := Moment.mk 4 1
def file (a b : Thing) : Refunds.Case := ⟨.automatic,.independent,substituted a b true,none,.none⟩
def run (a b c : Thing) :=
  returnFile (file a b) [⟨1,1,⟨4,0⟩,⟨4,3,2,c,1,true⟩⟩] date
def one (a : Thing) := run a a a

theorem allKinds :
    one (.shares 1)=some ⟨⟨8,0,0,2,true⟩,3,2,1,1⟩ ∧
    one (.bonds 1)=some ⟨⟨8,0,0,2,true⟩,3,2,1,1⟩ ∧
    one (.otherSecurity 1)=some ⟨⟨8,0,0,2,true⟩,3,2,1,1⟩ ∧
    one (.goods 1)=some ⟨⟨8,0,0,2,true⟩,3,2,1,1⟩ ∧
    one (.individual 1)=none ∧ one (.money 1)=none ∧
    run (.bonds 1) (.bonds 2) (.bonds 1)=none ∧
    run (.shares 1) (.bonds 1) (.shares 1)=none ∧
    run (.bonds 1) (.bonds 1) (.bonds 2)=some ⟨⟨8,0,0,2,true⟩,3,2,0,2⟩ ∧
    run (.bonds 1) (.bonds 1) (.money 1)=some ⟨⟨8,0,0,2,true⟩,3,2,0,2⟩ ∧
    covers (substituted (.goods 1) (.goods 1) false) date=false ∧
    Income.answer ⟨file (.bonds 1) (.bonds 1),1,.includeFee,3,true,false,false⟩ [] date .negotiated=none := by
  repeat' first | apply And.intro | rfl

def resize (a b : Thing) (time : Moment := ⟨3,5⟩) :=
  let x := substituted a a true
  let f := {x with trigger:={x.trigger with atTime:=time}}
  let w := act 2 (.money 8 {give with asset:=b})
  (changes f conditions [release,w] ⟨3,3⟩).map (fun z => (z.cash,z.freed))

theorem step :
    resize (.goods 1) (.goods 1)=some (6,4) ∧
    resize (.shares 1) (.shares 1)=some (6,4) ∧
    resize (.bonds 1) (.bonds 1)=some (6,4) ∧
    resize (.otherSecurity 1) (.otherSecurity 1)=some (6,4) ∧
    resize (.bonds 1) (.bonds 2)=none ∧ resize (.goods 1) (.money 1)=none ∧
    resize (.goods 1) (.goods 1) ⟨3,0⟩=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Reserve.InKind.Example
