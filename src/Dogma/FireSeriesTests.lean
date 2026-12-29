import Dogma.FireFinding
import Dogma.FaultFireTests
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace Dogma.Redress.Fault.Fire.Tests
open Trials (day)
open Ground.Tests (merchant)
def p : Dossier := ⟨store,⟨explosion,report⟩⟩
def q : Dossier :=
  ⟨{store with id:=87,warehouse:=41},
    ⟨{explosion with id:=21,target:=87,warehouse:=41},{report with incident:=87,factor:=21}⟩⟩
def judge := series .text merchant (day 6)
def change (d : Dossier) (r : CauseReport) := {d with link:={d.link with report:=r}}
def missingOne := change p {report with unavoidable:=.no}
def missingTwo := change q {q.link.report with extraordinary:=.no}
def shifted := {q with accident:={q.accident with started:=⟨3,1⟩}}
def old (ls : List Dossier) :=
  resolve .business .text {merchant with events:=entries merchant (day 6) ls} (day 6)

theorem collision :
    p.accident.id≠q.accident.id ∧ p.accident.warehouse≠q.accident.warehouse ∧
    event p.accident p.link=event q.accident q.link ∧ old [p,q]=.inconsistent ∧
    old [p,shifted]=.force ∧ judge [p,q]=some .force ∧ judge [q,p]=some .force ∧
    judge [p,shifted]=some .force ∧ judge [p,p]=none ∧
    judge [p,change p {report with stated:=day 7}]=some .force ∧
    judge [p,change q {q.link.report with extraordinary:=.conflict}]=none ∧
    judge [p,{q with link:={q.link with source:={q.link.source with warehouse:=42}}}]=none := by
  repeat' first | apply And.intro | decide | rfl

theorem separate :
    judge [missingOne,missingTwo]=some .risk ∧ judge [missingTwo,missingOne]=some .risk ∧
    judge [p,missingTwo]=some .force ∧ judge [missingOne,q]=some .force ∧
    judge [change p {report with connection:=.unknown},missingTwo]=some .risk ∧
    series .addedControl merchant (day 6) [p,q]=some .risk ∧
    series .addedControl merchant (day 6) [change p {report with control:=.yes},q]=some .force ∧
    series .text {merchant with events:=[Trials.fire 5]} (day 6) [p,q]=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Fault.Fire.Tests
