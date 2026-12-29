import Dogma.ActorTrials
import Dogma.EventKeys


set_option autoImplicit false
namespace Dogma.Redress.Actors.Work
open Actor

theorem attributedTo (i a p) :
    worker i a=.party p ↔
      Service a.office i.debt a.happened ∧ substantial i.debt=true ∧ a.status=.yes ∧ a.atWork=.yes ∧
      a.happened.time.through i.event=true ∧ i.kind≠.none ∧ a.caused=.yes ∧
      i.debt.debtor=p := by
  have eq : worker i a=.party p ↔ results i a=.yes ∧ i.debt.debtor=p := by
    unfold worker
    cases results i a <;> simp
  rw [eq,damage,act]
  simp only [and_assoc]

theorem notOutside (b a ds) (h : imputed b a=.yes) :
    let r := Frame.mk b a.happened [a.office] ds
    actor r.jobs b a.happened=b.debtor ∧ r.remote=false := by
  have k := ((act ..).mp h).1
  have u : actor [a.office] b a.happened=b.debtor :=
    (own_act ..).mpr (.inr ⟨a.office,by simp,k⟩)
  exact ⟨u,by simp [Frame.remote,u]⟩

def submit (f : Fault.File) (t : Moment) (xs : List Action) (l : Loss) :=
  if f.breach.debt.debtor != f.breach.debt.creditor &&
      (f.breach.kind==.missing || f.breach.kind==.defective) &&
      EventKeys.distinct (xs.map fun a => a.happened.uid) then
    joint f t xs l else none

theorem receipt (f t xs l b) : submit f t xs l=some b ↔
    f.breach.debt.debtor≠f.breach.debt.creditor ∧
    (f.breach.kind=.missing ∨ f.breach.kind=.defective) ∧
    EventKeys.Unique (xs.map fun a => a.happened.uid) ∧
    Many.Distinct (xs.map Action.key) ∧ (∀ x ∈ xs, results f.breach x≠.conflict) ∧
    (∃ x ∈ xs, results f.breach x=.yes) ∧ Fault.award .business .text f t l=some b := by
  rw [submit,Defects.if_result]
  simp only [joint_iff,EventKeys.distinct_iff,Bool.and_eq_true,Bool.or_eq_true,
    bne_iff_ne,beq_iff_eq,and_assoc]

theorem responsible (f t xs l b) (h : submit f t xs l=some b) :
    b.units=l.units ∧ b.debtor=f.breach.debt.debtor ∧ b.creditor=f.breach.debt.creditor ∧
    ∃ a∈xs, worker f.breach a=.party b.debtor := by
  rw [submit,Defects.if_result] at h
  obtain ⟨u,v,w⟩ := once _ _ _ _ _ h.2
  obtain ⟨x,m,r⟩ := ((joint_iff ..).mp h.2).2.2.1
  exact ⟨u,v,w,x,m,by simp [worker,r,v]⟩

open Trials
open Fault.Trials (day)
def money (k : Breach) (xs : List Action) :=
  (submit {fault with breach:={fault.breach with kind:=k}} (day 5) xs loss).map
    fun b => (b.debtor,b.units)
theorem fileCases :
    money .missing [employee]=some (10,40) ∧
    money .defective [employee,second]=some (10,40) ∧
    money .defective [employee,{employee with key:=8}]=none ∧
    money .none [employee]=none ∧ money .missing [{employee with caused:=.no}]=none ∧
    worker fault.breach {employee with caused:=.unknown}=.needFact ∧
    worker fault.breach {employee with happened:={employee.happened with time:=day 6}}=.absent ∧
    imputed debt {employee with caused:=.no}=.yes := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Actors.Work
