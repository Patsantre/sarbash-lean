import Dogma.GuaranteeDeskTests



set_option autoImplicit false
namespace Dogma.Guarantee.Desk
inductive Style where | advice | quoted deriving DecidableEq, Repr
structure Demand where
  forDoc : Key
  claimant : Person
  bank : Person
  written : Bool
  pages : List Call.Bundle.Need


def need (s : Style) (d : Intake.Dispatch) : Demand :=
  let g := d.text
  ⟨g.id,g.parties.named,g.parties.guarantor,s==.quoted,d.filing.required⟩
def plan (x : Case) (s : Style) := need s x.file.copy.sent
def obey (x : Case) (s : Style) : Check :=
  if entry x && resolved x then
    allKnown [some ((main x).fromParty==(plan x s).claimant),
      some (!(plan x s).written || Call.written (request x)),covered x]
  else none
theorem fixed (x : Case) (s : Style) :
    (plan x s).pages=(policy x).required ∧ (plan x s).forDoc=(doc x).id ∧
    (plan x s).bank=(doc x).parties.guarantor ∧ ((plan x s).written=true ↔ s=.quoted) := by
  exact ⟨rfl,rfl,rfl,beq_iff_eq _ _⟩
theorem asWritten (x : Case) :
    obey x .quoted=some true ↔ entry x=true ∧ resolved x=true ∧
      (main x).fromParty=(doc x).parties.named ∧ Call.written (request x)=true ∧
      covered x=some true := by
  cases e : entry x <;> cases r : resolved x <;>
    simp [obey,e,r,passes,plan,need,doc,and_assoc]
theorem completeForm (x : Case) (c : (papers x).all (fun a => a.conforms.isSome)=true) :
    obey x .quoted=some true ↔ entry x=true ∧ resolved x=true ∧
      (main x).fromParty=(doc x).parties.named ∧ Call.written (request x)=true ∧
      Call.Bundle.Fits (policy x).required (papers x) := by
  simp [asWritten,covered,c,complete]
theorem separate (x : Case) (e : obey x .quoted=some true) :
    obey x .advice=some true := by
  obtain ⟨a,b,c,_,d⟩ := (asWritten x).mp e
  unfold doc at c
  simp [obey,a,b,c,d,plan,need,passes]
theorem preserved (x q s) : obey (changeTruth x q) s=obey x s := rfl
namespace Trial
open Pause.Scrutiny.Trial (home)
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
def alone := book {home with copy:=Pause.Maturity.Trial.sent {} 20,request:=Call.file,stamps:=[]}
def spoken := {alone with file:={alone.file with request:={Call.file with form:=.oral}}}
theorem contrast :
    obey alone .quoted=some true ∧ clean alone=true ∧ (plan alone .quoted).pages=[] ∧
    obey spoken .advice=some true ∧ obey spoken .quoted=some false ∧
    defects spoken=[.request] ∧
    obey (later true) .quoted=some true ∧ obey (later false) .quoted=some false ∧
    obey (annex []) .quoted=some true ∧ defects (annex [])=[.request] ∧
    obey (courier false) .quoted=some true ∧ answer (courier false) .late=none ∧
    obey withheld .quoted=none ∧ defects withheld=[.late] := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Guarantee.Desk
