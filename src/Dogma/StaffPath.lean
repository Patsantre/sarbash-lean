import Dogma.StaffTask



set_option autoImplicit false
namespace Dogma.Redress.Actors.Tasks

inductive Scope where | separate | jobRole deriving Repr,DecidableEq

def onDuty (v : Scope) (b : Bond) (e : Entry) :=
  let j := e.what.office
  j.staff==e.what.actor && j.employer==b.debtor && j.deal==b.deal && e.deal==j.deal &&
  j.debt==b.key && j.onDuty && (v==Scope.jobRole || j.staff != b.creditor) &&
  j.staff != b.debtor && j.fromTime.through e.time && j.untilTime.all (e.time.earlier ·)

def Service (v : Scope) (b : Bond) (e : Entry) :=
  let j := e.what.office
  j.staff=e.what.actor ∧ j.employer=b.debtor ∧ j.deal=b.deal ∧ e.deal=j.deal ∧
  j.debt=b.key ∧ j.onDuty=true ∧ (v=.jobRole ∨ j.staff≠b.creditor) ∧
  j.staff≠b.debtor ∧ j.fromTime.through e.time=true ∧
    ∀ d,j.untilTime=some d → e.time.earlier d=true

theorem office (v b e) : onDuty v b e=true ↔ Service v b e := by
  cases g : e.what.office.untilTime <;> simp [onDuty,Service,Option.all,g,and_assoc]

def accept (v : Scope) (a : Register) (b : Bond) (t : Moment) (e : Entry) :=
  if paper a b e && e.time.through t && b.debtor != b.creditor && substantial b then
    some (if onDuty v b e then hinge e.what.staff e.what.atWork else .no)
  else none

def Act (v : Scope) (a : Register) (b : Bond) (t : Moment) (e : Entry) :=
  Document a b e ∧ e.time.through t=true ∧ b.debtor≠b.creditor ∧
  substantial b=true ∧ Service v b e ∧ e.what.staff=.yes ∧ e.what.atWork=.yes

theorem own (v a b t e) : accept v a b t e=some .yes ↔ Act v a b t e := by
  simp only [accept,Act,←office,←job,Bool.and_eq_true,bne_iff_ne]
  split
  · next h =>
    cases g : onDuty v b e <;> simp [g,h,verified]
  · next h =>
    simp_all [and_assoc]

theorem human (v a b t e) (h : accept v a b t e=some .yes) :
    a.kind e.what.actor=.human ∧ e.what.actor≠b.debtor ∧
    ∃ j,a.jobs e.what.job=some j ∧ j.assigned=e.what.actor ∧
      j.employer=b.debtor ∧ Valid b e.time j := by
  obtain ⟨d,_,_,_,s,_⟩ := (own ..).mp h
  have u : e.what.actor≠b.debtor := s.1 ▸ s.2.2.2.2.2.2.2.1
  refine ⟨d.1,u,?_⟩
  obtain ⟨j,k,r⟩ := d.2.2.2.1
  have w := d.2.2.2.2
  generalize e.what.help=ls at w
  cases w with
  | direct i f _ => rw [k] at i;cases i;exact ⟨j,k,r,f.1,f⟩
  | indirect i f _ _ => rw [k] at i;cases i;exact ⟨j,k,r,f.1,f⟩

theorem difference (a b t e) :
    accept .jobRole a b t e=some .yes ∧ accept .separate a b t e≠some .yes ↔
    Act .jobRole a b t e ∧ e.what.actor=b.creditor := by
  rw [own,Ne,own]
  apply and_congr_right
  rintro ⟨d,u,k,valid,s,v,w⟩
  obtain ⟨p,y,o,m,g,f,_,z⟩ := s
  constructor
  · intro n
    by_cases q : e.what.actor=b.creditor
    · exact q
    exact (n ⟨d,u,k,valid,⟨p,y,o,m,g,f,.inr (fun i => q (p.symm.trans i)),z⟩,v,w⟩).elim
  intro q h
  rcases h.2.2.2.2.1.2.2.2.2.2.2.1 with i|i
  · contradiction
  exact i (p.trans q)

def earlierAction (x : Action) (k : Key) (ls : List Key) : Entry :=
  ⟨x.happened.uid,x.happened.deal,x.happened.time,
    ⟨x.happened.what.giver,x.office,k,ls,x.status,x.atWork⟩⟩

theorem old (a : Register) (b : Bond) (t : Moment) (x : Action) (k ls) (g : x.happened.what.forKey=b.key)
    (r : b.debtor≠b.creditor) (j : Document a b (earlierAction x k ls))
    (u : x.happened.time.through t=true) :
    accept .separate a b t (earlierAction x k ls)=some .yes ↔ imputed b x=.yes := by
  rw [own,act]
  constructor
  · rintro ⟨_,_,_,valid,⟨p,f,y,c,q,o,z,w⟩,m,n⟩
    refine ⟨⟨p,f,y,c,q,g.trans q.symm,o,?_,w⟩,valid,m,n⟩
    rcases z with h|h
    · contradiction
    exact h
  rintro ⟨⟨p,f,y,c,q,_,o,z,w⟩,valid,m,n⟩
  exact ⟨j,u,r,valid,⟨p,f,y,c,q,o,.inr z,w⟩,m,n⟩
end Dogma.Redress.Actors.Tasks
