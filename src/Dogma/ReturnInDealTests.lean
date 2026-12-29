import Dogma.ReturnInDeal
import Dogma.GuaranteeClosingTests
set_option autoImplicit false
set_option maxHeartbeats 13300000
set_option maxRecDepth 26000
namespace Dogma.Guarantee.End.Accord.Closing.InDeal.Tests
open Accord.Trials (pact actual)
open Closing.Trial (two loose done check close pay atCut)
open Window.Example (part last)

def read (x : File) (r := Reading.term) :=
  (evaluate r (.combined x.source)).map fun z => (z.1,z.2.1,z.2.2.map (fun e => e.uid))
def returned := close two actual
def wrong := {actual with item:={actual.item with recipient:=2}}
def copy := {actual with item:={actual.item with item:=.copyOnly}}
def conflict := {pact with wording:={pact.wording with acceptance:={pact.wording.acceptance with text:=9}}}

theorem oneDocument :
    check (entry two.source)=none ∧ check (entry returned.source)=none ∧
    check two=done ∧ read two=loose ∧ read two .always=loose ∧
    read (atCut returned 15 0)=loose ∧ read (atCut returned 15 1)=done ∧
    read (atCut returned 15 1) .always=done ∧
    read (close two wrong)=loose ∧ read (close two copy)=loose ∧
    read {returned with source:={returned.source with assent:=some conflict}}=loose := by
  repeat' first | apply And.intro | rfl

def afterReturn := Ledger.money 2 15 2 8 1
theorem precedence :
    read (pay two [part])=some (false,99,[]) ∧
    read (pay two [part,last 3])=some (true,100,[]) ∧
    read (atCut (pay two [part]) 21 0)=some (true,99,[]) ∧
    read (atCut (pay returned [part,afterReturn]) 15 2)=some (true,99,[2]) ∧
    read (atCut (pay two [part,afterReturn]) 15 2)=some (true,100,[]) := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.End.Accord.Closing.InDeal.Tests
