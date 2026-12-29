import Dogma.AssumedRollEffects
import Dogma.AssumedWarrantyTests
import Dogma.AssumedSuretyPeriod
import Dogma.AssumedBundleTests
import Dogma.AssumedSaleTrials
set_option autoImplicit false
set_option maxRecDepth 37000
set_option maxHeartbeats 15000000
namespace Dogma.Assumption.Roll.Tests
open Protection
open Defence (Time)
open Independent.Trials (base splitView)
open Backup.Funding.Cases (basic)
open Backup.Tests (third papers personal msg early)
open ScopeOfRight.Series (caseFile)
open Defence.Aged.Tests (business rest)

def join (f : Defence.File) (t : Time) (version:=4) (who:=f.agreement.ref.original) :=
  let r := f.agreement.ref
  let party := Obligations.DebtAssumption.Assent.mk {r with version} who t
  {f with facts:={f.facts with assents:=party::f.facts.assents}}

def terms (i : Nat) (v:=4) (p:=2) :=
  Independent.answer .term {base with record:=join base.record ⟨15,i⟩ v p}

theorem original :
    Independent.answer .term base=splitView ∧
    terms 0=none ∧ terms 1=none ∧ terms 2=splitView ∧
    terms 1 5=splitView ∧ terms 1 4 7=splitView ∧ terms 1 4 9=none := by
  repeat' first | apply And.intro | rfl

def support (i : Nat) :=
  let f := basic.file
  Backup.Funding.assess {basic with file:={f with record:=join f.record ⟨9,i⟩}}
def thing (i : Nat) :=
  let y := Backup.Tests.third (Backup.Tests.asset [Backup.Tests.agreed]) 0 early
  Backup.pledge .bilateral {y with record:=join y.record ⟨9,i⟩}
def basket (i : Nat) :=
  let x := caseFile []
  ScopeOfRight.Series.answer {x with file:=join x.file ⟨6,i⟩}
def price (i : Nat) := Defence.Price.Trials.run (join (Defence.Aged.Tests.business []) ⟨6,i⟩)
def pairAt (i : Nat) := Defence.Pair.atFour (join (Defence.Tests.file .release) ⟨4,i⟩)

theorem related :
    support 0=none ∧ support 1=Backup.Tests.both 70 ∧
    thing 0=none ∧ thing 1=Backup.Tests.both 70 ∧
    basket 0=(none,none,none) ∧ basket 1=ScopeOfRight.Series.whole ∧
    price 0=none ∧ price 1=rest ∧
    pairAt 0=none ∧ pairAt 1=some (false,true) := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Roll.Tests
