import Dogma.ActorTrials
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Dogma.Redress.Actors.Dated
open Trials
open Fault.Trials (day)

def via (a : Action) := (Actor.actor [a.office] debt a.happened,imputed debt a)
def alsoCreditor :=
  {employee with
    office:={employee.office with staff:=20}
    happened:={employee.happened with what:={employee.happened.what with giver:=20}}}

theorem staff :
    via employee=(10,.yes) ∧ via alsoCreditor=(20,.no) ∧
    via {employee with office:={employee.office with untilTime:=some (day 5)}}=(30,.no) ∧
    via {employee with office:={employee.office with untilTime:=some ⟨5,1⟩}}=(10,.yes) ∧
    via {employee with office:={employee.office with fromTime:=⟨5,1⟩}}=(30,.no) := by
  repeat' first | apply And.intro | rfl

theorem notReceived (c : Defects.Case) (f : c.asOf.earlier c.frame.proposal.time=true)
    (k : Defects.Link) :
    Defects.because {c with delivered:=true} k=Defects.because {c with delivered:=false} k := by
  have z : c.frame.proposal.time.through c.asOf=false := by
    rw [Moment.before_iff] at f
    rw [←Bool.not_eq_true,Moment.through_iff]
    omega
  simp [Defects.because,Defects.linked,Defects.absence,Defects.arrived,Defects.atDeadline,z]

def appointment : Defects.Link := ⟨6,7,30,⟨8,9⟩,.yes⟩
def failure := Defects.notPerformed 7 11
def delivered := {failure with delivered:=true}
def subject : Issue := .omission appointment
def proof (c : Defects.Case) (x : Issue) (p : Person) : Dossier :=
  ⟨subjectOf c x,outsider (causeAt c x) p false c.asOf,c.frame.principal⟩
def harm (c : Defects.Case) :=
  {loss with deal:=c.frame.principal.deal,obligation:=c.frame.principal.key,atTime:=c.asOf}
def recovered (c : Defects.Case) (x : Issue) (p : Person) (a : Dossier) :=
  (costOf c x a (harm c) p).map Bond.units

theorem sameCase :
    Defects.because failure appointment=some 10 ∧
    Defects.because delivered appointment=some 10 ∧
    Defects.quality .context delivered=none ∧
    Defects.because {delivered with asOf:=day 11} appointment=none ∧
    Defects.quality .context {delivered with asOf:=day 11}=some 10 ∧
    recovered delivered subject 10 (proof failure subject 10)=some 40 ∧
    recovered delivered subject 30 (proof failure subject 30)=none ∧
    recovered delivered subject 10 (proof failure (.quality .context) 10)=none ∧
    recovered Defects.work (.quality .literal) 30 (proof Defects.work (.quality .literal) 30)=some 40 ∧
    recovered Defects.work (.quality .literal) 30
      ⟨.transfer Defects.work.frame.proposal,outsider fault.breach 30 false Defects.work.asOf,Defects.work.frame.principal⟩=none ∧
    costOf Defects.work (.quality .literal)
      ⟨.transfer Defects.work.frame.proposal,outsider fault.breach 30 false (day 5),Defects.work.frame.principal⟩ loss 30=none ∧
    recovered Defects.work (.quality .context) 30 (proof Defects.work (.quality .literal) 30)=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Actors.Dated
