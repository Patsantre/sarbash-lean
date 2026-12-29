import Dogma.NoticeAcceptanceOrder





set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Repeat.NoticeService.ByAct.Crossing
open NoticeThing (Transfer Mail)
open Accepted.Completion (Scope)
open Parts (Part acts keys total select)

def obligation (v : Scope) (x : Transfer) (ps : List Part) (z : Accepted.State) : Option Duty :=
  let u := since v x ps
  if z = .ended ∧ covered x .ordinary u then some ⟨x.notice,u⟩ else none

def answer (v : Scope) (x : Transfer) (ps : List Part) (s : Mail) (z : Accepted.State) : Answer :=
  let o := obligation v x ps z
  ⟨z,o,attempts s,Parts.follow o s⟩

def inspect (v : Scope) (ok : Evidence) (x : Transfer) (ps : List Part) (s : Mail) :=
  if allowed ok x s.asOf ps && delivered (select x ps) s.asOf
    then (states v (select x ps) s.asOf).map (answer v x ps s)
  else []

def Grounds (v : Scope) (ok : Evidence) (x : Transfer) (ps : List Part) (t : Moment) (d : Duty) :=
  Fit ok x t ps ∧ Actual (select x ps) t ∧ Ended v (select x ps) t ∧
  Protected x .ordinary (since v x ps) ∧ d = ⟨x.notice,since v x ps⟩

theorem rows (v ok x ps s y) : y ∈ inspect v ok x ps s ↔
    Fit ok x s.asOf ps ∧ Actual (select x ps) s.asOf ∧
    y.state ∈ states v (select x ps) s.asOf ∧
    y.duty = obligation v x ps y.state ∧ y.observed = attempts s ∧
    y.mail = Parts.follow y.duty s := by
  unfold inspect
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
    dsimp only at p
    split at p
    · rename_i a
      rw [a.1] at g
      exact ⟨f,h,(end_iff ..).mp g,(covered_iff ..).mp a.2,(Option.some.inj p).symm⟩
    contradiction
  rintro ⟨f,h,g,c,rfl⟩
  refine ⟨answer v x ps s .ended,(rows ..).mpr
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

theorem deliveredBy {x : Transfer} {ps t} (h : Actual (select x ps) t) :
    x.time.through t=true := by
  have a := h.2.2.2.2.2.2.2.2
  cases ps <;> exact a

theorem confirmedBy {x : Transfer} {ps t r}
    (h : Ended (.decision r) (select x ps) t) :
    x.time.earlier x.record.decision.time=true ∧ x.record.decision.time.through t=true := by
  obtain ⟨_,_,_,_,_,_,_,_,i,j,_⟩ := h.1
  cases ps <;> exact ⟨i,j⟩

theorem whole {v ok x p ps t d} (h : Grounds v ok x (p::ps) t d) :
    ok = .yes ∧ total x (p::ps) = x.file.debt.units ∧ d.about=x.notice ∧
    Protected x .ordinary d.since ∧
    (∀ a ∈ p::ps, Taken x t a) ∧
    ∀ u ∈ acts (p::ps), Qualifies x.file.debt u := by
  obtain ⟨⟨q,_,f⟩,_,_,c,rfl⟩ := h
  obtain ⟨n,b,e⟩ := f.2.2.2.2.2
  have u := (received_iff ..).mpr b
  exact ⟨q,by rw [total,u,e],rfl,c,f.2.2.2.2.1,fun z i =>
    (f.2.2.2.1.2.2.2.2.2 _ (List.mem_append_of_mem_left _ i)).1⟩

theorem bounded {v ok x ps t d} (h : Grounds v ok x ps t d) :
    d.since.through t=true ∧ ∀ p∈ps,p.reply.time.through t=true := by
  have hp : ∀ p∈ps,p.reply.time.through t=true := by
    cases ps with
    | nil => simp
    | cons p ps =>
      intro a m
      obtain ⟨_,_,_,_,_,_,_,_,_,_,k⟩ := (whole h).2.2.2.2.1 a m
      exact k
  refine ⟨?_,hp⟩
  rw [h.2.2.2.2]
  cases v with
  | delivery => exact deliveredBy h.2.1
  | decision r => exact (last_iff ..).mpr ⟨(confirmedBy h.2.2.1).2,hp⟩

theorem effective {r ok x ps t d} (h : Grounds (.decision r) ok x ps t d) (u) :
    d.since.through u=true ↔ x.record.decision.time.through u=true ∧
      ∀ p∈ps,p.reply.time.through u=true := by
  rw [h.2.2.2.2]
  exact last_iff ..

theorem sameDate {v} {x : Transfer} {ps t}
    (g : Ended v (select x ps) t) (h : ∀ p∈ps,p.reply.time.earlier x.time=true) :
    since v x ps = point v x := by
  cases v with
  | delivery => rfl
  | decision r =>
    apply (unchanged ..).mpr
    intro p m
    simp [Moment.through,Moment.trans (h p m) (confirmedBy g).1]

theorem earlier_iff (v ok x ps t d) :
    Pieces.Grounds v ok x ps t d ↔ Grounds v ok x ps t d ∧
      ∀ p∈ps,p.reply.time.earlier x.time=true := by
  constructor
  · rintro ⟨f,h,g,c,rfl⟩
    obtain ⟨k,a⟩ := (serial _ _ _ _ (deliveredBy h)).mp f
    exact ⟨⟨k,h,g,by rwa [sameDate g a],by rw [sameDate g a]⟩,a⟩
  rintro ⟨⟨f,h,g,c,rfl⟩,a⟩
  rw [sameDate g a] at c ⊢
  exact ⟨(serial _ _ _ _ (deliveredBy h)).mpr ⟨f,a⟩,h,g,c,rfl⟩

theorem oldMail (v ok x ps s d r) :
    (∃ y ∈ Pieces.inspect v ok x ps s, y.duty = some d ∧ y.mail=some r) ↔
    (∃ y ∈ inspect v ok x ps s, y.duty = some d ∧ y.mail=some r) ∧
      ∀ p∈ps,p.reply.time.earlier x.time=true := by
  rw [Pieces.mail_iff,mail_iff,earlier_iff]
  exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,c⟩⟩

end Dogma.Repeat.NoticeService.ByAct.Crossing
