import Dogma.NoticeContribution



set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Dogma.Repeat.NoticeService.ByAct.Pieces
open NoticeThing (Transfer Mail)
open Accepted.Completion (Scope)
open Parts (Part acts total keys prior Taken select)

def chain (x : Transfer) (ps : List Part) :=
  x.record.order.claim == x.file.debt && x.record.awards.isEmpty &&
  EventKeys.distinct (keys x ps) &&
  Personal.Promise.Natural.proper x.file x.time (acts ps ++ [x.act]) &&
  ps.all (prior x) && total x ps == x.file.debt.units

def History (x : Transfer) (ps : List Part) :=
  x.record.order.claim = x.file.debt ∧ x.record.awards = [] ∧ EventKeys.Unique (keys x ps) ∧
  Personal.Promise.Natural.History x.file x.time (acts ps ++ [x.act]) ∧
  (∀ p ∈ ps, Taken x p) ∧ ∃ n, Received x.file.debt x.time (acts ps) n ∧
    n + x.act.what.units = x.file.debt.units

theorem chain_iff (x ps) : chain x ps = true ↔ History x ps := by
  have empty : x.record.awards.isEmpty = true ↔ x.record.awards = [] := by
    cases x.record.awards <;> simp [List.isEmpty]
  simp only [chain,Bool.and_eq_true,History,beq_iff_eq,empty,EventKeys.distinct_iff,
    Personal.Promise.Natural.history_iff,List.all_eq_true,Parts.prior_iff,←received_iff,
    exists_eq_left',total,and_assoc]

def allowed (ok : Evidence) (x : Transfer) : List Part → Bool
  | [] => true
  | p::ps => ok == .yes && concrete x.file.debt && chain x (p::ps)

def Fit (ok : Evidence) (x : Transfer) : List Part → Prop
  | [] => True
  | p::ps => ok = .yes ∧ Kind x.file.debt ∧ History x (p::ps)

theorem allowed_iff (ok x ps) : allowed ok x ps = true ↔ Fit ok x ps := by
  cases ps <;> simp [allowed,Fit,kinds,chain_iff,and_assoc]

def inspect (v : Scope) (ok : Evidence) (x : Transfer) (ps : List Part) (s : Mail) :=
  let u := select x ps
  if allowed ok x ps && delivered u s.asOf
    then (states v u s.asOf).map (answer v x .ordinary s)
  else []

def Grounds (v : Scope) (ok : Evidence) (x : Transfer) (ps : List Part) (t : Moment) (d : Duty) :=
  Fit ok x ps ∧ Actual (select x ps) t ∧ Ended v (select x ps) t ∧
  Protected x .ordinary (point v x) ∧ d = ⟨x.notice,point v x⟩

theorem rows (v ok x ps s y) : y ∈ inspect v ok x ps s ↔
    Fit ok x ps ∧ Actual (select x ps) s.asOf ∧
    y.state ∈ states v (select x ps) s.asOf ∧
    y.duty = obligation v x .ordinary y.state ∧ y.observed = attempts s ∧
    y.mail = Parts.follow y.duty s := by
  simp only [inspect,Bool.and_eq_true,allowed_iff,actual_iff]
  split
  · rename_i h
    simp only [Bool.and_eq_true,allowed_iff,actual_iff] at h
    simp only [List.mem_map,h.1,h.2,true_and]
    constructor
    · rintro ⟨z,m,rfl⟩
      exact ⟨m,rfl,rfl,rfl⟩
    rintro ⟨m,p,q,r⟩
    refine ⟨_,m,?_⟩
    cases y
    simp only [answer] at *
    rw [← p,← q,← r]
  · rename_i h
    simp only [Bool.and_eq_true,allowed_iff,actual_iff] at h
    simp only [List.not_mem_nil,false_iff]
    exact fun k => h ⟨k.1,k.2.1⟩

theorem duty_iff (v ok x ps s d) :
    (∃ y ∈ inspect v ok x ps s, y.duty = some d) ↔ Grounds v ok x ps s.asOf d := by
  constructor
  · rintro ⟨y,m,p⟩
    obtain ⟨f,h,g,e,_⟩ := (rows ..).mp m
    rw [e,obligation] at p
    split at p
    · rename_i a
      rw [a.1] at g
      exact ⟨f,h,(end_iff ..).mp g,(covered_iff ..).mp a.2,(Option.some.inj p).symm⟩
    contradiction
  rintro ⟨f,h,g,c,rfl⟩
  refine ⟨answer v x .ordinary s .ended,(rows ..).mpr
    ⟨f,h,(end_iff ..).mpr g,rfl,rfl,rfl⟩,?_⟩
  simp [answer,obligation,covered_iff,c]

theorem mail_iff (v ok x ps s d r) :
    (∃ y ∈ inspect v ok x ps s, y.duty = some d ∧ y.mail = some r) ↔
    Grounds v ok x ps s.asOf d ∧ Parts.Full d s ∧ Checked d (Parts.later d s) ∧
      r = NoticeThing.report d.about (Parts.later d s) := by
  rw [← duty_iff,← Parts.follow_iff]
  constructor
  · rintro ⟨y,m,h,p⟩
    have g := ((rows ..).mp m).2.2.2.2.2
    rw [h] at g
    exact ⟨⟨y,m,h⟩,g.symm.trans p⟩
  rintro ⟨⟨y,m,h⟩,p⟩
  exact ⟨y,m,h,by rw [((rows ..).mp m).2.2.2.2.2,h,p]⟩

theorem whole {v ok x p ps s y d} (m : y ∈ inspect v ok x (p::ps) s)
    (a : y.duty=some d) :
    ok = .yes ∧ History x (p::ps) ∧ total x (p::ps) = x.file.debt.units ∧
    d.about=x.notice ∧ d.since=point v x ∧
    Protected x .ordinary d.since ∧
    ∀ u ∈ acts (p::ps), Qualifies x.file.debt u := by
  obtain ⟨⟨q,_,h⟩,_,_,c,rfl⟩ := (duty_iff ..).mp ⟨y,m,a⟩
  obtain ⟨n,b,e⟩ := h.2.2.2.2.2
  have u : volume x.file.debt x.time (acts (p::ps)) = n := (received_iff ..).mpr b
  exact ⟨q,h,by rw [total,u,e],rfl,rfl,c,fun z i =>
    (h.2.2.2.1.2.2.2.2.2 _ (List.mem_append_of_mem_left _ i)).1⟩

theorem single (v ok x s) :
    inspect v ok x [] s = ByAct.inspect v x .ordinary s := by
  simp [inspect,allowed,select,ByAct.inspect]

theorem serviceFit (x : Transfer) (ps) (k : Key) (a : x.file.debt.object=.service k) :
    Fit .yes x ps ↔ Parts.Fit x ps := by
  cases ps with
  | nil => exact Iff.rfl
  | cons p ps =>
    have b : Kind x.file.debt := .inr ⟨k,.inl a⟩
    have c : ∃ j, x.file.debt.object=.service j := ⟨_,a⟩
    simp only [Fit,b,Parts.Fit,Parts.Series,c,History,true_and]

theorem serviceDuty (v) (x : Transfer) (ps s d k) (a : x.file.debt.object=.service k) :
    (∃ y ∈ inspect v .yes x ps s, y.duty=some d) ↔
    ∃ y ∈ Parts.inspect v x ps s, y.duty=some d := by
  rw [duty_iff,Parts.possible_iff,Grounds,Parts.Ground,serviceFit _ _ k a]
  have subject : (select x ps).file.debt.object=.service k := by cases ps <;> exact a
  have f : Actual (select x ps) s.asOf ↔ Facts (select x ps) s.asOf := by
    constructor
    · rintro ⟨_,o,r,l,n,g,u,h,j⟩
      exact ⟨.inr ⟨_,subject⟩,o,r,l,n,g,u,h,j⟩
    · intro h
      exact ⟨.inr ⟨_,.inl subject⟩,h.own,h.same,h.history,h.volume,h.received,h.quality,h.place,h.seen⟩
  rw [f]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro h
  rw [← ends_iff v h]
  cases v with
  | delivery => rw [Accepted.Completion.direct]; rfl
  | decision r => rw [Accepted.Completion.confirmed]; rfl

end Dogma.Repeat.NoticeService.ByAct.Pieces
