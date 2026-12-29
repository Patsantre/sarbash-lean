import Dogma.FaultFire
import Dogma.FaultGroundTests
set_option autoImplicit false
set_option maxHeartbeats 4100000
namespace Dogma.Redress.Fault.Fire
open Ground (Record)
theorem release (v) (a : File) (t f z)
    (ok : Record v {a with events:=event f z::a.events} t)
    (clean : Ground.effort a t≠.conflict) (noOther : a.events=[]) (no : Ground.observed a t=none) :
    reading v a t f (some z)=(.assess,some .force) ↔
    z.report.stated.through (record a.close t)=true ∧ Related a.breach f z ∧
    candidate z.source.origin=true ∧ (∀ e ∈ inputs z, e=.yes) ∧
    force v a.breach (record a.close t) (event f z)=true := by
  have w := excuse .business v _ _ ok.valid ok.act ok.wrong ok.obstacles
  have same : resolve .business v {a with events:=event f z::a.events} t=.force ↔
      force v a.breach (record a.close t) (event f z)=true := by
    unfold Ground.effort at clean
    unfold Ground.observed degree at no
    rw [w]
    simp [degree,clean,no,noOther]
  rw [heard,same]

theorem named (v i k) (e : Event) (o : e.cause=Cause.supplier ∨ e.cause=.shortage ∨
    e.cause=.funds ∨ ∃ n, e.cause=.excluded n) :
    force v i k e=false ∧ inIssue i k e=false := by
  have a : e.cause≠.external := by rcases o with p|p|p|⟨_,p⟩ <;> simp [p]
  exact ⟨ordinary v i k e a,outside i k e a⟩

namespace Tests
open Trials (day fire)
open Ground.Tests (merchant)
def store : Accident := ⟨88,42,4,7,day 3,some (day 5)⟩
def explosion : Factor := ⟨22,88,42,day 2,.industrial⟩
def report : CauseReport := ⟨88,22,day 5,.yes,.yes,.yes,.yes,.yes,.yes,.unknown⟩
def read (z := report) (g := explosion) (f := store) (a := merchant) (v := Strength.text) :=
  reading v a (day 6) f (some ⟨g,z⟩)
theorem reason :
    reading .text merchant (day 6) store none=(.alone,some .risk) ∧
    read report=(.assess,some .force) ∧
    read {report with connection:=.unknown}=(.missing,some .risk) ∧
    read {report with connection:=.conflict}=(.conflict,none) ∧
    read {report with connection:=.no}=(.negative,some .risk) ∧
    read {report with major:=.no}=(.negative,some .risk) ∧
    read {report with unexpected:=.no}=(.negative,some .risk) ∧
    read {report with extraordinary:=.no}=(.assess,some .risk) ∧
    read {report with unavoidable:=.no}=(.assess,some .risk) ∧
    read {report with impossible:=.no}=(.assess,some .risk) ∧
    read report explosion store merchant .addedControl=(.assess,some .risk) ∧
    read {report with control:=.yes} explosion store merchant .addedControl=(.assess,some .force) := by
  repeat' first | apply And.intro | rfl

theorem records :
    read {report with stated:=day 3}=(.broken,none) ∧
    read {report with stated:=day 7}=(.hidden,some .risk) ∧
    read {report with incident:=80}=(.broken,none) ∧
    read {report with factor:=80}=(.broken,none) ∧
    read report {explosion with warehouse:=9}=(.broken,none) ∧
    read report {explosion with happened:=day 4}=(.broken,none) ∧
    read report explosion {store with restored:=some (day 4)}=(.assess,some .risk) ∧
    read report {explosion with origin:=.supplier}=(.excluded,some .risk) ∧
    read report {explosion with origin:=.funds}=(.excluded,some .risk) ∧
    read report {explosion with origin:=.shortage}=(.excluded,some .risk) ∧
    read report {explosion with origin:=.excluded 99}=(.excluded,some .risk) ∧
    read report {explosion with origin:=.funds} store {merchant with events:=[fire 5]}=(.excluded,some .force) ∧
    read report {explosion with origin:=.war}=(.assess,some .force) ∧
    read {report with unavoidable:=.no} {explosion with origin:=.war}=(.assess,some .risk) ∧
    read {report with extraordinary:=.unknown} {explosion with origin:=.natural}=(.assess,some .risk) := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Redress.Fault.Fire
