import Dogma.NoticeService





set_option autoImplicit false
namespace Dogma.Repeat.NoticeService.Parts
open NoticeThing (Transfer)
open Accepted.Completion (Scope)

structure Part where
  goods : Quality.Event
  faulty : Bool
  reply : Item Accepted.Decision
  deriving Repr, DecidableEq

def prior (x : Transfer) (p : Part) :=
  let b := x.file.debt
  let a := p.goods.act
  let d := p.reply
  p.goods.received && !p.faulty &&
  Standard.response .alternative x.record.order.atPlace p.goods.place == .yes &&
  d.deal == b.deal && d.what.byWhom == b.creditor && d.what.debt == b.key &&
  d.what.forEvent == a.uid && d.what.finalReceipt == .yes &&
  a.time.earlier d.time && d.time.through x.record.order.due && d.time.earlier x.time

def Taken (x : Transfer) (p : Part) :=
  p.goods.received = true ∧ p.faulty = false ∧
  Standard.Allowed .alternative x.record.order.atPlace p.goods.place ∧
  p.reply.deal = x.file.debt.deal ∧ p.reply.what.byWhom = x.file.debt.creditor ∧
  p.reply.what.debt = x.file.debt.key ∧ p.reply.what.forEvent = p.goods.act.uid ∧
  p.reply.what.finalReceipt = .yes ∧ p.goods.act.time.earlier p.reply.time = true ∧
  p.reply.time.through x.record.order.due = true ∧ p.reply.time.earlier x.time = true

theorem prior_iff (x p) : prior x p = true ↔ Taken x p := by
  simp [prior,Taken,and_assoc,Standard.correct_iff]

def acts (ps : List Part) := ps.map (fun p => p.goods.act)

def keys (x : Transfer) (ps : List Part) :=
  x.act.uid :: x.record.decision.uid ::
    (ps.map (fun p => p.goods.act.uid) ++ ps.map (fun p => p.reply.uid))

def total (x : Transfer) (ps : List Part) :=
  volume x.file.debt x.time (acts ps) + x.act.what.units

def chain (x : Transfer) (ps : List Part) :=
  service x.file.debt.object && x.record.order.claim == x.file.debt &&
  x.record.awards.isEmpty && EventKeys.distinct (keys x ps) &&
  Personal.Promise.Natural.proper x.file x.time (acts ps ++ [x.act]) &&
  ps.all (prior x) && total x ps == x.file.debt.units

def Series (x : Transfer) (ps : List Part) :=
  (∃ k, x.file.debt.object = .service k) ∧ x.record.order.claim = x.file.debt ∧
  x.record.awards = [] ∧ EventKeys.Unique (keys x ps) ∧
  Personal.Promise.Natural.History x.file x.time (acts ps ++ [x.act]) ∧
  (∀ p ∈ ps, Taken x p) ∧
  ∃ n, Received x.file.debt x.time (acts ps) n ∧ n + x.act.what.units = x.file.debt.units

theorem chain_iff (x ps) : chain x ps = true ↔ Series x ps := by
  have empty : x.record.awards.isEmpty = true ↔ x.record.awards = [] := by
    cases x.record.awards <;> simp [List.isEmpty]
  simp only [chain,Bool.and_eq_true,Series,service_iff,beq_iff_eq,empty,EventKeys.distinct_iff,
    Personal.Promise.Natural.history_iff,List.all_eq_true,prior_iff,← received_iff,
    exists_eq_left',total,and_assoc]



def last (x : Transfer) : Transfer :=
  let b := {x.file.debt with units := x.act.what.units}
  {x with
    file := {x.file with debt := b}
    record := {x.record with order := {x.record.order with claim := b}}}

def select (x : Transfer) : List Part → Transfer
  | [] => x
  | _ :: _ => last x

def allowed (x : Transfer) : List Part → Bool
  | [] => true
  | p :: ps => chain x (p :: ps)

def Fit (x : Transfer) : List Part → Prop
  | [] => True
  | p :: ps => Series x (p :: ps)

theorem allowed_iff (x ps) : allowed x ps = true ↔ Fit x ps := by
  cases ps <;> simp [allowed,Fit,chain_iff]

def outcomes (v : Scope) (x : Transfer) (ps : List Part) (t : Moment) :=
  if allowed x ps then stages v (select x ps) t else []

theorem single (v x t) : outcomes v x [] t = stages v x t := by rfl

theorem outcome_iff (v x ps t e) :
    e ∈ outcomes v x ps t ↔ Fit x ps ∧ Describes v (select x ps) t e := by
  by_cases h : Fit x ps <;> simp [outcomes,allowed_iff,h,stages_iff]

def Ground (v : Scope) (x : Transfer) (ps : List Part) (t : Moment) (d : Duty) :=
  Fit x ps ∧ Facts (select x ps) t ∧ Ends v (select x ps) t ∧
    Protected x .ordinary (point v x) ∧ d = ⟨x.notice,point v x⟩

theorem same_clock (v x ps) : point v (select x ps) = point v x := by
  cases ps <;> cases v <;> rfl

theorem duty_iff (v x ps t e d) :
    e ∈ outcomes v x ps t ∧ arise x .ordinary e = some d ↔
    Ground v x ps t d ∧ e = stage v (select x ps) (some true) .ended := by
  constructor
  · rintro ⟨m,a⟩
    obtain ⟨fit,f⟩ := (outcome_iff ..).mp m
    obtain ⟨u,prot,n⟩ := (arise_iff ..).mp a
    obtain ⟨h,r,k,rfl⟩ := (completion_iff ..).mp ⟨(stages_iff ..).mpr f,u⟩
    rw [same_clock] at k
    rw [k] at prot
    exact ⟨⟨fit,h,(ends_iff v h).mp r,prot,by cases d; simp_all only [Duty.mk.injEq]⟩,rfl⟩
  rintro ⟨⟨fit,h,r,prot,rfl⟩,rfl⟩
  have z := (completion_iff v (select x ps) t (stage v (select x ps) (some true) .ended)
    (point v x)).mpr ⟨h,(ends_iff v h).mpr r,(same_clock ..).symm,rfl⟩
  exact ⟨(outcome_iff ..).mpr ⟨fit,(stages_iff ..).mp z.1⟩,(arise_iff ..).mpr ⟨z.2,prot,rfl⟩⟩

end Dogma.Repeat.NoticeService.Parts
