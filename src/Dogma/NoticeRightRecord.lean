import Dogma.NoticeRightTransfer
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Repeat.NoticeService.InRight
open NoticeThing (Transfer Letter Mail Report)
open Accepted.Completion (Scope)
open Cession.TermsAt (ledger successor)



def waiting (v : Scope) (x : Transfer) (t : Moment) :=
  match v with
  | .delivery => false
  | .decision _ => !(x.record.decision.time.through t)

def choices (v : Scope) (x : Transfer) (t : Moment) :=
  if waiting v x t then [none] else (Accepted.Completion.read v x.record t).map some

def May (v : Scope) (x : Transfer) (t : Moment) (s : Option Accepted.State) :=
  (waiting v x t=true ∧ s=none) ∨
  (waiting v x t=false ∧ ∃ a ∈ Accepted.Completion.read v x.record t, some a=s)

theorem choice_iff (v x t s) : s ∈ choices v x t ↔ May v x t s := by
  cases h : waiting v x t <;> simp [choices,May,h]

theorem completion (v x t) (h : Actual x t) :
    May v x t (some .ended) ↔ Ends v x t := by
  have ok : Ends v x t → waiting v x t=false := by
    cases v with
    | delivery => intro; rfl
    | decision r =>
      intro e
      have seen := ((Accepted.Completion.confirmed r ..).mp ((finalAct _ h).mpr e)).1
      obtain ⟨_,_,_,_,_,_,_,_,_,u,_⟩ := seen
      simp [waiting,u]
  simp [May,finalAct v h]
  exact ok

def start (v : Scope) (x : Transfer) (s : Option Accepted.State) : Option Duty :=
  if s=some .ended ∧ covered x .ordinary (point v x)=true then some ⟨x.notice,point v x⟩
  else none

theorem start_iff (v x s d) : start v x s=some d ↔
    s=some .ended ∧ Protected x .ordinary (point v x) ∧ d=⟨x.notice,point v x⟩ := by
  unfold start
  split
  · next h => simp [h.1,(covered_iff ..).mp h.2,eq_comm]
  next h => simp only [covered_iff] at h; simp [←and_assoc,h]

structure Result where
  amount : Nat
  holder : Person
  state : Option Accepted.State
  duty : Option Duty
  observed : List (Letter × NoticeThing.Receipt)
  mail : Option Report
  deriving Repr, DecidableEq

def row (v : Scope) (x : Transfer) (s : Mail) (b : Cession.Mail.State)
    (k : Option Accepted.State) : Result :=
  let d := start v x k
  ⟨b.current.b.units,b.current.b.creditor,k,d,attempts s,Parts.follow d s⟩

def inspect (v : Scope) (i : Case) (s : Mail) : List Result :=
  let x := i.transfer
  match title i with
  | none => []
  | some (_,b) =>
    if paid x s.asOf then (choices v x s.asOf).map (row v x s b)
    else []

def Reading (v : Scope) (i : Case) (s : Mail) (a b : Cession.Mail.State)
    (k : Option Accepted.State) :=
  Conveyed i a b ∧ Actual i.transfer s.asOf ∧ May v i.transfer s.asOf k

theorem graph (v i s y) : y ∈ inspect v i s ↔
    ∃ a b k, Reading v i s a b k ∧ row v i.transfer s b k = y := by
  simp only [Reading,←title_iff,←paid_iff,←choice_iff]
  unfold inspect
  dsimp only
  cases h : title i with
  | none => simp
  | some pair =>
    obtain ⟨a,b⟩ := pair
    cases g : paid i.transfer s.asOf <;> simp [g,List.mem_map,and_assoc]

def Owed (v : Scope) (i : Case) (s : Mail) (d : Duty) :=
  let x := i.transfer
  (∃ a b, Conveyed i a b) ∧ Actual x s.asOf ∧ Ends v x s.asOf ∧
  Protected x .ordinary (point v x) ∧ d=⟨x.notice,point v x⟩

theorem duty_iff (v i s d) : (∃ y ∈ inspect v i s, y.duty=some d) ↔ Owed v i s d := by
  constructor
  · rintro ⟨y,m,k⟩
    obtain ⟨a,b,w,⟨h,g,p⟩,rfl⟩ := (graph ..).mp m
    obtain ⟨rfl,u,e⟩ := (start_iff v i.transfer w d).mp k
    exact ⟨⟨a,b,h⟩,g,(completion _ _ _ g).mp p,u,e⟩
  · rintro ⟨⟨a,b,h⟩,g,r,u,e⟩
    have k := (completion v _ _ g).mpr r
    exact ⟨_,(graph ..).mpr ⟨a,b,_,⟨h,g,k⟩,rfl⟩,(start_iff ..).mpr ⟨rfl,u,e⟩⟩

theorem mail_of_row {v i s y d} (m : y ∈ inspect v i s) (k : y.duty=some d) :
    y.observed=attempts s ∧ y.mail=Parts.follow (some d) s := by
  obtain ⟨_,b,w,_,rfl⟩ := (graph ..).mp m
  change start v i.transfer w=some d at k
  exact ⟨rfl,by simp [row,k]⟩

theorem mail_iff (v i s d r) :
    (∃ y ∈ inspect v i s, y.duty=some d ∧ y.mail=some r) ↔
    Owed v i s d ∧ Parts.Full d s ∧ Checked d (Parts.later d s) ∧
    r=NoticeThing.report d.about (Parts.later d s) := by
  rw [←Parts.follow_iff,←duty_iff]
  constructor
  · rintro ⟨y,m,k,p⟩
    exact ⟨⟨y,m,k⟩,(mail_of_row m k).2.symm.trans p⟩
  · rintro ⟨⟨y,m,k⟩,p⟩
    exact ⟨y,m,k,(mail_of_row m k).2.trans p⟩

theorem sameHistory {v i s y} (m : y ∈ inspect v i s) :
    y.holder=i.transfer.file.debt.creditor ∧ 0<y.amount ∧
    ∃ a b, title i=some (a,b) ∧
      y.amount + b.toHolder + b.toOthers=i.link.original.b.units ∧
      Cession.Mail.review i.sale.initial i.sale.box i.transfer.time (i.sale.journal a)=some b := by
  obtain ⟨a,b,k,⟨h,_,_⟩,rfl⟩ := (graph ..).mp m
  have ok := (title_iff ..).mpr h
  obtain ⟨_,c,_,_,n,p,r⟩ := parties ok
  exact ⟨c,p,a,b,ok,n,r⟩

end Dogma.Repeat.NoticeService.InRight
