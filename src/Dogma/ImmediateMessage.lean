import Dogma.LiveDuty
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Repeat.Immediate
open Life Life.Ledger Mixed Revision Integrated



structure Stamp where
  time : Moment
  prompt : Dogma.Evidence
  deriving Repr, DecidableEq
structure Message where
  payment : EventId
  debt : DebtId
  sender : Dogma.Person
  recipient : Dogma.Person
  sent : Stamp
  got : Option Stamp
  deriving Repr, DecidableEq

def atEvent (e : Event) : Moment := ⟨e.day,e.order⟩

def visible (cut : Moment) (msg : Message) := msg.sent.time.through cut

def arrival (cut : Moment) (msg : Message) :=
  msg.got.bind fun x => if x.time.through cut then some x else none

def concerns (d : Duty) (cut : Moment) (m : Message) :=
  m.payment==d.paid.id && m.debt==d.paid.debt &&
  m.sender==d.debtor && m.recipient==d.surety &&
  (atEvent d.paid).earlier m.sent.time &&
  (arrival cut m).all fun r => m.sent.time.earlier r.time

def Related (d : Duty) (cut : Moment) (m : Message) :=
  m.payment=d.paid.id ∧ m.debt=d.paid.debt ∧ m.sender=d.debtor ∧ m.recipient=d.surety ∧
  (atEvent d.paid).earlier m.sent.time=true ∧
  ∀ a, m.got=some a → a.time.through cut=true → m.sent.time.earlier a.time=true

theorem concerns_iff (d cut m) : concerns d cut m=true ↔ Related d cut m := by
  cases h : m.got with
  | none => simp [concerns,Related,arrival,h,Option.all,and_assoc]
  | some a =>
    cases k : a.time.through cut <;> simp [concerns,Related,arrival,h,k,Option.all,and_assoc]

def act (cut : Moment) (m : Message) : Trigger → Option Stamp
  | .dispatch => some m.sent
  | .delivery => arrival cut m

def timely (cut : Moment) (m : Message) (a : Trigger) : Dogma.Evidence :=
  ((act cut m a).map Stamp.prompt).getD .no

theorem found (cut m a) :
    timely cut m a=.yes ↔ ∃ x, act cut m a=some x ∧ x.prompt=.yes := by
  cases h : act cut m a <;> simp [timely,h]

structure Scope where
  expired : Dogma.Evidence
  exhaustive : Dogma.Evidence
  deriving Repr, DecidableEq

inductive Finding where
  | performed
  | missed
  | pending
  | unknown
  | conflict
  deriving Repr, DecidableEq

def picks (v : Dogma.Evidence) (xs : List Dogma.Evidence) := xs.any fun x => x==v

def decideAt (s : Scope) (xs : List Dogma.Evidence) :=
  if picks .yes xs then Finding.performed
  else if s.expired=.conflict ∨ s.exhaustive=.conflict ∨ picks .conflict xs=true then .conflict
  else if s.expired=.no then .pending
  else if s.expired=.yes ∧ s.exhaustive=.yes ∧ xs.all (· == .no)=true then .missed
  else .unknown

theorem performed_iff (s xs) : decideAt s xs=.performed ↔ .yes ∈ xs := by
  have e : picks .yes xs=true ↔ .yes ∈ xs := by simp [picks,List.any_eq_true]
  unfold decideAt
  rw [←e]
  split
  · simp [*]
  rename_i h
  simp only [h,iff_false]
  split
  · simp
  split
  · simp
  split <;> simp

theorem missed_iff (s xs) : decideAt s xs=.missed ↔
    s.expired=.yes ∧ s.exhaustive=.yes ∧ ∀ e ∈ xs, e=.no := by
  have nil : (∀ e ∈ xs, e=Dogma.Evidence.no) → ∀ u, u≠.no → picks u xs=false := by
    intro all u diff
    rw [Bool.eq_false_iff]
    simp [picks,List.any_eq_true]
    exact fun m => diff (all _ m)
  constructor
  · unfold decideAt
    repeat' first | split | contradiction
    all_goals intro a; try contradiction
    all_goals rename_i h; simpa only [List.all_eq_true,beq_iff_eq] using h
  rintro ⟨a,b,t⟩
  simp [decideAt,a,b,nil t .yes (by decide),nil t .conflict (by decide),List.all_eq_true]
  exact t

end Dogma.Repeat.Immediate
