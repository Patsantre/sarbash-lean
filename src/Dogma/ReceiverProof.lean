import Dogma.CreditorTrials
import Dogma.EventKeys



set_option autoImplicit false
namespace Dogma.Redress.Cooperate.Receiver

inductive Standard where | fault | risk deriving DecidableEq, Repr
structure Matter where
  id : Key
  debt : Bond
  unit : Nat
  start : Moment
  deriving DecidableEq, Repr
structure Statement where
  subject : Matter
  who : Person
  standard : Standard
  acts : Fault.Review
  event : Option Fault.Event
  deriving DecidableEq, Repr
structure Delegate where
  party : Person
  byWhom : Person
  since : Moment
  untilTime : Option Moment
  role : Role
  proof : Statement
  deriving DecidableEq, Repr
structure File where
  issue : Matter
  owner : Statement
  roster : List Delegate
  known : Option Moment
  close : Option Moment
  deriving DecidableEq, Repr

def attempt (s : Statement) : Incident := ⟨s.subject.debt,s.subject.start,.missing⟩
def actsAt (s : Statement) : Fault.Review :=
  ⟨finding s.subject.start s.acts.diligence,finding s.subject.start s.acts.allMeasures⟩
def eventAt (s : Statement) := s.event.map fun e =>
  {e with makesImpossible:=finding s.subject.start e.makesImpossible}

def impediment (s : Statement) (k : Moment) :=
  (eventAt s).any (Fault.force .text (attempt s) k)
def bad (s : Statement) (k : Moment) :=
  Fault.care (actsAt s) k==.conflict || (eventAt s).any (Fault.defective (attempt s) k .text)
def proven (s : Statement) (k : Moment) :=
  if bad s k then Evidence.conflict else
  if impediment s k || (s.standard==.fault && Fault.care (actsAt s) k==.yes)
  then .yes else .unknown

theorem basis (s k) : proven s k=.yes ↔ bad s k=false ∧
    ((∃ e, eventAt s=some e ∧ Fault.force .text (attempt s) k e=true) ∨
      s.standard=.fault ∧ Fault.visible (actsAt s).diligence k=.yes ∧
        Fault.visible (actsAt s).allMeasures k=.yes) := by
  cases b : bad s k <;> cases z : eventAt s <;>
    simp [proven,b,impediment,z,Option.any,Fault.proper,and_assoc]
  rename_i e
  cases Fault.force .text (attempt s) k e <;> simp

def k (x : File) (t : Moment) := Fault.record x.close t
def appointed (x : File) (r : Delegate) :=
  r.byWhom==x.issue.debt.creditor && r.party != x.issue.debt.creditor &&
  r.party != x.issue.debt.debtor && r.since.through x.issue.start &&
  r.untilTime.all (x.issue.start.earlier ·) && r.proof.subject==x.issue && r.proof.who==r.party

def valid (x : File) (c : Delay.Calendar) (t : Moment) :=
  x.issue.debt==c.debt && c.debt.debtor != c.debt.creditor &&
  Delay.creditor c x.issue.unit x.issue.start && x.issue.start.through (k x t) &&
  x.known.any (fun u => u.inside x.issue.start (k x t)) &&
  x.owner.subject==x.issue && x.owner.who==x.issue.debt.creditor &&
  EventKeys.distinct (x.roster.map (·.party)) && x.roster.all (appointed x)

def Linked (x : File) (c : Delay.Calendar) (t : Moment) :=
  x.issue.debt=c.debt ∧ c.debt.debtor≠c.debt.creditor ∧
  Delay.creditor c x.issue.unit x.issue.start=true ∧ x.issue.start.through (k x t)=true ∧
  (∃ u, x.known=some u ∧ u.inside x.issue.start (k x t)=true) ∧
  x.owner.subject=x.issue ∧ x.owner.who=x.issue.debt.creditor ∧
  EventKeys.Unique (x.roster.map (·.party)) ∧ ∀ r ∈ x.roster, appointed x r=true

theorem valid_iff (x c t) : valid x c t=true ↔ Linked x c t := by
  cases a : x.known <;> simp [valid,Linked,EventKeys.distinct_iff,a,Option.any,List.all_eq_true,and_assoc]

def note (x : File) (t : Moment) (s : Statement) : Fault.Finding :=
  ⟨k x t,proven s (k x t)⟩
def person (x : File) (t : Moment) (r : Delegate) : Agent :=
  ⟨r.party,r.byWhom,x.issue.debt.deal,x.issue.debt.key,r.role,true,note x t r.proof⟩
def reply (x : File) (t : Moment) : Defence :=
  ⟨note x t x.owner,x.roster.map (person x t),x.close⟩
def state (x : File) (t : Moment) :=
  liable .all x.issue.debt t (reply x t)

def decision (x : File) (c : Delay.Calendar) (t : Moment) (l : Loss) :=
  if valid x c t then some (c.debt.creditor,state x t,
    recover .all c x.issue.unit x.issue.start t (reply x t) l)
  else none

theorem replyUnchanged (x c t) (h : Linked x c t) :
    Defence.atEvent x.issue.start (reply x t)=reply x t := by
  have step (s) : finding x.issue.start (note x t s)=note x t s := by
    simp [note,finding,h.2.2.2.1]
  have agent (r) : Agent.atEvent x.issue.start (person x t r)=person x t r := by
    simp [Agent.atEvent,person,step]
  simp only [reply,Defence.atEvent,List.map_map,Function.comp_def,step,agent]

theorem loss (x c t l p d b) : decision x c t l=some (p,d,some b) ↔
    Linked x c t ∧ p=c.debt.creditor ∧ d=.yes ∧ state x t=.yes ∧
      Interest (reverse c.debt x.issue.start) t l ∧ l.id≠c.debt.key ∧
      newDuty (reverse c.debt x.issue.start) l=b := by
  cases ok : valid x c t with
  | false => simp [decision,ok,←valid_iff]
  | true =>
    have v := (valid_iff ..).mp ok
    have after : x.close.any (·.earlier x.issue.start)=false := by
      have q := v.2.2.2.1
      cases e : x.close with
      | none => rfl
      | some u =>
        simp [k,Fault.record,e,Option.any,Moment.before_iff,Moment.through_iff] at q ⊢
        rw [← Bool.not_eq_true,Moment.before_iff]
        split at q <;> omega
    have after' : (reply x t).close.any (·.earlier x.issue.start)=false := after
    simp only [decision,ok,if_true,Option.some.injEq,Prod.mk.injEq,remedy,v,v.2.2.1,
      after',replyUnchanged _ _ _ v,← burden,true_and,state,v.1]
    constructor
    · rintro ⟨hp,hd,i,z,m,u⟩
      exact ⟨hp.symm,hd.symm.trans z,z,i,m,u⟩
    · rintro ⟨hp,hd,z,i,m,u⟩
      exact ⟨hp.symm,z.trans hd.symm,i,z,m,u⟩

end Dogma.Redress.Cooperate.Receiver
