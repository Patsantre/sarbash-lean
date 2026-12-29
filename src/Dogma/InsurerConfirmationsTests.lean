import Dogma.InsurerConfirmationsLaw
import Dogma.InsurerAgentTests

set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Cession.Policy.Insurance.Batch.Payee.Agent.Confirmations.Tests
open Dogma.Cession.Policy.Insurance.Batch.Payee.Agent.Cases
open Batch.Payee.Examples (otherCert)


def second := fact out .yes finalDay
def negative := fact out .no finalDay
def replay (f : Recipient.File) (ns : List Finding) (t := finalDay) (xs := [a,out]) :=
  Confirmations.read (file xs) otherCert f ns paid t

theorem twoConfirmations :
    run Cases.current [Cases.yes,second]=[] ∧
    figures (replay Cases.current [Cases.yes,second] shownAt).values=[(74,43,74,23,43,0)] ∧
    figures (replay Cases.current [Cases.yes,second]).values=[(74,74,74,23,74,0)] ∧
    figures (replay Cases.current [second,Cases.yes,second]).values=[(74,74,74,23,74,0)] ∧
    (replay Cases.current [second,Cases.yes,second]).notes=[second,Cases.yes,second] ∧
    (replay Cases.current [Cases.yes,second]).recognized=[a,out] ∧
    (replay Cases.current [Cases.yes,second] finalDay [a,out,out]).values=[] := by
  repeat' first | apply And.intro | rfl

theorem negativePair :
    run Cases.later [Cases.no,negative]=[] ∧
    figures (replay Cases.later [Cases.no,negative]).values=[(31,31,31,66,31,0)] ∧
    (replay Cases.later [Cases.no,negative]).separate=[out] ∧
    (replay Cases.current [Cases.no,negative]).values=[] ∧
    (replay Cases.later [Cases.yes,second]).values=[] ∧
    (replay Cases.current [Cases.yes,negative]).values=[] ∧
    figures (replay Cases.current [Cases.yes,negative] shownAt).values=[(74,43,74,23,43,0)] := by
  repeat' first | apply And.intro | rfl

def reason (ns : List Finding) (f := Cases.current) := explain (file [a,out]) f ns finalDay out
def stranger := fact b .yes shownAt
def inconclusive := fact out .unknown shownAt
def premature := fact out .yes ⟨1,9⟩

theorem distinguish :
    reason []=.missing ∧ reason [inconclusive]=.unknown ∧
    reason [Cases.yes,inconclusive]=.unknown ∧ reason [Cases.yes,negative]=.conflict ∧
    reason [Cases.yes,stranger]=.wrongWire ∧ reason [Cases.yes,premature]=.wrongWire ∧
    reason [Cases.yes,second] Cases.later=.inconsistent ∧ reason [Cases.yes,second]=.confirmed ∧
    reason [Cases.no,negative] Cases.later=.excluded ∧
    (replay Cases.current [Cases.yes,stranger]).values=[] ∧
    (replay Cases.current [Cases.yes,inconclusive]).values=[] ∧
    (replay Cases.current [Cases.yes,premature]).values=[] ∧
    (replay Cases.current [{Cases.yes with beneficiary:=88},second]).values=[] ∧
    (replay Cases.current [{Cases.yes with loss:=50},second]).values=[] ∧
    (replay Cases.current [second] shownAt).values=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Policy.Insurance.Batch.Payee.Agent.Confirmations.Tests
