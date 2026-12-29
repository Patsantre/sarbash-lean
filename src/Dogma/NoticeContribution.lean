import Dogma.NoticeFollowup



set_option autoImplicit false
namespace Dogma.Repeat.NoticeService.ByAct
open NoticeThing (Transfer Mail Letter Report Receipt)
open Accepted (State)
open Accepted.Completion (Scope)

def concrete (b : Bond) : Bool :=
  match b.object with
  | .thing _ => b.units == 1
  | .service _ | .work _ | .contribution _ | .information _ | .help _ | .check _ => true
  | _ => false

def Kind (b : Bond) : Prop :=
  Transfer.Subject b ∨ ∃ j, b.object = .service j ∨ b.object = .contribution j ∨
    b.object = .information j ∨ b.object = .help j ∨ b.object = .check j

theorem kinds (b) : concrete b = true ↔ Kind b := by
  cases e : b.object <;> simp [Kind,Transfer.Subject,concrete,e]

def delivered (x : Transfer) (t : Moment) :=
  concrete x.file.debt && x.cause == .paid && x.record.order.claim == x.file.debt &&
  Personal.Promise.Natural.proper x.file x.time [x.act] &&
  x.act.what.units == x.file.debt.units && x.record.goods.received && !x.record.faulty &&
  Standard.response .alternative x.record.order.atPlace x.record.goods.place == .yes &&
  x.time.through t

def Actual (x : Transfer) (t : Moment) :=
  Kind x.file.debt ∧ x.cause = .paid ∧ x.record.order.claim = x.file.debt ∧
  Personal.Promise.Natural.History x.file x.time [x.act] ∧
  x.act.what.units = x.file.debt.units ∧ x.record.goods.received = true ∧ x.record.faulty = false ∧
  Standard.Allowed .alternative x.record.order.atPlace x.record.goods.place ∧
  x.time.through t = true

theorem actual_iff (x t) : delivered x t = true ↔ Actual x t := by
  simp only [delivered,Actual,kinds,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',
    Personal.Promise.Natural.history_iff,Standard.correct_iff,and_assoc]

theorem parties {x t} (h : Actual x t) :
    x.file.debt.conduct = .doAct ∧ Qualifies x.file.debt x.act ∧
    x.act.what.units = x.file.debt.units :=
  ⟨h.2.2.2.1.1,(h.2.2.2.1.2.2.2.2.2 _ (by simp)).1,h.2.2.2.2.1⟩



def states (v : Scope) (x : Transfer) (t : Moment) : List State :=
  match v with
  | .delivery => Accepted.Completion.read v x.record t
  | .decision _ =>
    if x.record.decision.time.through t then Accepted.Completion.read v x.record t
    else [.noConclusion]

def Ended (v : Scope) (x : Transfer) (t : Moment) :=
  match v with
  | .delivery => x.record.otherGround = false ∧ x.record.goods.act.time.through t = true ∧
      Accepted.Proper x.record
  | .decision r =>
      Accepted.Frame x.record t ∧ x.record.decision.what.finalReceipt.allows true = true ∧
      x.record.otherGround = false ∧
      (Accepted.Proper x.record ∨ r = Accepted.View.acceptance ∨ r = Accepted.View.qualitySurvives ∧ x.record.faulty = false)

theorem end_iff (v x t) : .ended ∈ states v x t ↔ Ended v x t := by
  cases v with
  | delivery => exact Accepted.Completion.direct ..
  | decision r =>
    simp only [states,Ended]
    split
    · exact Accepted.Completion.confirmed ..
    · rename_i early
      have impossible : ¬ Accepted.Frame x.record t := fun h => early h.2.2.2.2.2.2.2.2.2.1
      simp [impossible]

structure Answer where
  state : State
  duty : Option Duty
  observed : List (Letter × Receipt)
  mail : Option Report

def obligation (v : Scope) (x : Transfer) (b : Background) (z : State) : Option Duty :=
  if z = .ended ∧ covered x b (point v x) then some ⟨x.notice,point v x⟩ else none

def answer (v : Scope) (x : Transfer) (b : Background) (s : Mail) (z : State) : Answer :=
  let o := obligation v x b z
  ⟨z,o,attempts s,Parts.follow o s⟩

def inspect (v : Scope) (x : Transfer) (b : Background) (s : Mail) :=
  if delivered x s.asOf then (states v x s.asOf).map (answer v x b s) else []

def Ground (v : Scope) (x : Transfer) (b : Background) (t : Moment) (d : Duty) :=
  Actual x t ∧ Ended v x t ∧ Protected x b (point v x) ∧ d = ⟨x.notice,point v x⟩

theorem rows_iff (v x b s y) : y ∈ inspect v x b s ↔
    Actual x s.asOf ∧ y.state ∈ states v x s.asOf ∧
    y.duty = obligation v x b y.state ∧ y.observed = attempts s ∧
    y.mail = Parts.follow y.duty s := by
  unfold inspect
  split
  · rename_i h
    simp only [List.mem_map,and_iff_right ((actual_iff ..).mp h)]
    constructor
    · rintro ⟨z,m,rfl⟩
      exact ⟨m,rfl,rfl,rfl⟩
    rintro ⟨m,p,q,r⟩
    refine ⟨_,m,?_⟩
    cases y
    simp only [answer] at *
    rw [← p,← q,← r]
  · rename_i h
    simp [mt (actual_iff ..).mpr h]

theorem duty_iff (v x b s d) :
    (∃ y ∈ inspect v x b s, y.duty = some d) ↔ Ground v x b s.asOf d := by
  constructor
  · rintro ⟨y,m,p⟩
    obtain ⟨h,g,e,_⟩ := (rows_iff ..).mp m
    rw [e,obligation] at p
    split at p
    · rename_i a
      rw [a.1] at g
      exact ⟨h,(end_iff ..).mp g,(covered_iff ..).mp a.2,(Option.some.inj p).symm⟩
    contradiction
  rintro ⟨h,g,c,rfl⟩
  refine ⟨answer v x b s .ended,(rows_iff ..).mpr
    ⟨h,(end_iff ..).mpr g,rfl,rfl,rfl⟩,?_⟩
  simp [answer,obligation,covered_iff,c]

theorem mail_iff (v x b s d r) :
    (∃ y ∈ inspect v x b s, y.duty = some d ∧ y.mail = some r) ↔
    Ground v x b s.asOf d ∧ Parts.Full d s ∧ Checked d (Parts.later d s) ∧
      r = NoticeThing.report d.about (Parts.later d s) := by
  rw [← duty_iff,← Parts.follow_iff]
  constructor
  · rintro ⟨y,m,h,p⟩
    have g := ((rows_iff ..).mp m).2.2.2.2
    rw [h] at g
    exact ⟨⟨y,m,h⟩,g.symm.trans p⟩
  rintro ⟨⟨y,m,h⟩,p⟩
  exact ⟨y,m,h,by rw [((rows_iff ..).mp m).2.2.2.2,h,p]⟩



theorem common (v x b s d)
    (old : Transfer.Subject x.file.debt ∨ ∃ j, x.file.debt.object = .service j) :
    (∃ y ∈ inspect v x b s, y.duty = some d) ↔
    ∃ y ∈ evaluate (.act v x b) s, y.duty = some d := by
  rw [duty_iff,possible_iff]
  have a : Actual x s.asOf ↔ Facts x s.asOf := by
    constructor
    · rintro ⟨_,o,r,k,n,g,l,p,j⟩
      exact ⟨old,o,r,k,n,g,l,p,j⟩
    · intro h
      refine ⟨?_,h.own,h.same,h.history,h.volume,h.received,h.quality,h.place,h.seen⟩
      rcases old with h|⟨j,e⟩
      · exact .inl h
      exact .inr ⟨j,.inl e⟩
  unfold Ground Grounds
  rw [a]
  apply and_congr_right
  intro h
  rw [← ends_iff v h]
  cases v with
  | delivery => rw [Accepted.Completion.direct]; rfl
  | decision r => rw [Accepted.Completion.confirmed]; rfl

end Dogma.Repeat.NoticeService.ByAct
