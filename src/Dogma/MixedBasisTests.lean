import Dogma.MixedBasis
import Dogma.MixedCreditsTests
set_option autoImplicit false
set_option maxHeartbeats 5400000
namespace Dogma.Redress.Shared.Division.Basis.Tests
open Division.Tests (ordinary one shared quarter q law contract issue later)
open Money.Tests (paid rest openBy)
open Shared.Trials (context broad theft)
open Fault.Trials (day missing)
def ungraded := {ordinary with grade:=none}
def silent : Hearing := {q with file:=ungraded}
def undecided := {silent with file:={ungraded with close:=some (day 8)}}
def duty := [(one,Answer.fixed shared)]
def seen (x : Hearing) (r:=Reading.finding) (v:=context) := rule r v x
def money (x : Hearing) (r:=Reading.finding) (d:=only 2) (ys : Money.Payments:=[]) :=
  pay r context x quarter d (day 8) ys

theorem votes :
    result q=.culpable ∧ result silent=.burden ∧ result undecided=.pending ∧
    seen q=duty ∧ seen silent=[(one,.openIssue)] ∧ seen silent .presumption=duty ∧
    seen undecided=[] ∧ seen undecided .presumption=[] ∧
    seen {silent with file:={ungraded with review:=⟨missing,missing⟩}}=[(one,.openIssue)] ∧
    money q=openBy 6 ∧ money silent=[] ∧ money silent .finding (only 0)=[] ∧
    money silent .presumption=openBy 6 ∧
    money silent .presumption (only 2) [paid,rest]=[(one,shared,⟨2,0,1⟩)] ∧
    money silent .finding (only 2) [paid,rest]=[] := by
  repeat' first | apply And.intro | rfl

def inc := {issue {Division.Tests.later with reasonable:=false} .yes .no with file:=ungraded}
def maybeBoth := {issue {theft with blame:=.unknown} .no .no with file:=ungraded}
def provenRisk := {q with file:={ordinary with facts:={ordinary.facts with basis:=.pact 9 .risk}}}

theorem different :
    result law=.risk ∧ seen law=duty ∧ seen contract=duty ∧
    seen law .finding broad=[(one,.fixed ⟨.may,false,false⟩)] ∧
    result provenRisk=.culpable ∧ seen provenRisk=duty ∧
    seen provenRisk .finding broad=seen law .finding broad ∧
    seen inc=[(⟨false,true,false⟩,.fixed ⟨.neither,true,false⟩)] ∧
    money inc .finding ⟨0,3,0,0,0⟩=[(⟨false,true,false⟩,⟨.neither,true,false⟩,⟨3,5,0⟩)] ∧
    seen maybeBoth=[(⟨false,false,false⟩,.fixed ⟨.neither,false,false⟩),(one,.openIssue)] ∧
    money maybeBoth=[] ∧ money maybeBoth .presumption=openBy 6 := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Shared.Division.Basis.Tests
