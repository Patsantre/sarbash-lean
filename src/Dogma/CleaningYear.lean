import Dogma.WorkOrThing
import Dogma.AstreinteChoiceTests



set_option autoImplicit false
namespace Dogma.Redress.Nature.Clean
open Replacement.Action (pressure)
open Choice.Tests (ruling file)
open Trials (reading)

def duty (i : Nat) : Bond :=
  {Cases.part with key:=7+i,object:=.service 81}
def due (i : Nat) := Moment.mk (7+30*i) 1
def endOf (i : Nat) := Moment.mk (if i=11 then 366 else 31+30*i) 0
def days := List.range 12

structure Work where
  shift : Nat
  worker : Person
  customer : Person
  room : Key
  arrived : Bool
  washed : Bool
  score : Option Nat
  accepted : Bool
  deriving Repr, DecidableEq

def action (w : Work) : Delivery :=
  ⟨7+w.shift,w.worker,w.customer,.service w.room,1⟩

inductive Step where | visit (w : Work) | bank (d : Delivery)
  deriving Repr,DecidableEq
abbrev Journal := List (Item Step)
def seen (xs : Journal) (t : Moment) := xs.filter fun e => e.time.through t
def fits (i : Nat) (e : Item Step) :=
  match e.what with
  | .visit w =>
    decide (i<12) && (duty i).direct ⟨e.uid,e.deal,e.time,action w⟩ &&
      (Moment.mk (1+30*i) 0).through e.time && e.time.earlier (endOf i) &&
      w.arrived && w.washed && w.score.any (fun k => decide (8≤k)) && w.accepted
  | .bank _ => false

def Done (i : Nat) (e : Item Step) :=
  ∃ w,e.what=.visit w ∧ i<12 ∧ w.shift=i ∧ e.deal=4 ∧ w.worker=2 ∧ w.customer=3 ∧
    w.room=81 ∧ (Moment.mk (1+30*i) 0).through e.time=true ∧ e.time.earlier (endOf i)=true ∧
    w.arrived=true ∧ w.washed=true ∧ (∃ k,w.score=some k ∧ 8≤k) ∧ w.accepted=true

theorem result (i e) : fits i e=true ↔ Done i e := by
  have add (a b : Nat) : 7+a=7+b ↔ a=b := ⟨Nat.add_left_cancel, congrArg (7+·)⟩
  cases h : e.what with
  | bank d => simp [fits,Done,h]
  | visit w =>
    cases q : w.score <;> simp [Done,fits,h,q,duty,Cases.part,Bond.direct,
      action,Option.any,add,and_assoc] <;> simp [and_comm,and_left_comm,and_assoc]

def given (i : Nat) (xs : Journal) (t : Moment) :=
  (seen xs t).filter (fits i)

theorem exactWork (i xs t e) : e∈given i xs t ↔ e∈xs ∧ e.time.through t=true ∧ Done i e := by
  simp [given,seen,List.mem_filter,result,and_assoc]

theorem separate (i j xs t e)
    (p : e∈given i xs t) (q : e∈given j xs t) : i=j := by
  obtain ⟨_,_,w,h,_,s,_⟩ := (exactWork ..).mp p
  obtain ⟨_,_,w',k,_,v,_⟩ := (exactWork ..).mp q
  rw [k] at h
  cases h
  exact s.symm.trans v

def pending (xs : Journal) (t : Moment) :=
  days.filter fun i => (given i xs t).isEmpty

theorem notCompleted (i xs t) : i∈pending xs t ↔
    i<12 ∧ ∀ e∈xs,e.time.through t=true → ¬ Done i e := by
  have empty (a : List (Item Step)) : a.isEmpty=true ↔ ¬∃ e,e∈a := by
    cases a with
    | nil => simp [List.isEmpty]
    | cons b l => simp [List.isEmpty]; exact ⟨b,by simp⟩
  have range : i∈days ↔ i<12 := by
    rw [show days=[0,1,2,3,4,5,6,7,8,9,10,11] from rfl]
    simp; omega
  simp [pending,range,List.mem_filter,empty,exactWork]

theorem bank (i xs t id d u p) :
    given i (xs++[⟨id,d,u,.bank p⟩]) t=given i xs t := by
  induction xs with
  | nil => cases k : u.through t <;> simp [given,seen,k,fits]
  | cons a xs ih =>
    unfold given seen at *
    cases k : a.time.through t <;> simp [List.filter_cons,k,ih]

theorem unchanged (xs t id d u p) :
    pending (xs++[⟨id,d,u,.bank p⟩]) t=pending xs t := by simp [pending,bank]

def dates (xs : Journal) (t : Moment) :=
  ((given 0 xs t).head?).map Item.time

def request (alternative : Bool) (xs : Journal) (t : Moment) : Choice.File :=
  let s := {Trials.claim (duty 0) with due:=due 0,alternative:=alternative,closed:=some (endOf 0),completed:=dates xs t}
  {file with case:={ruling with suit:=s}}

def permits (alt : Bool) (xs : Journal) (t : Moment) (rate : Nat) :=
  let q := request alt xs t
  pressure .lastResort (.service 81) q.case.suit q.case.date .money &&
  Choice.allowed reading .principles q rate

theorem lawful (alt xs t rate) : permits alt xs t rate=true ↔
    alt=false ∧ Choice.Permitted reading .principles (request alt xs t) rate := by
  rw [permits,Bool.and_eq_true,Choice.text]
  constructor
  · intro g
    have s := (Replacement.Action.limited ..).mp g.1
    exact ⟨s.2.2.2.2.2.2.resolve_left (by decide) |>.2,g.2⟩
  rintro ⟨rfl,h⟩
  obtain ⟨_,_,_,legal,_⟩ := h.1
  obtain ⟨a,b,c,d,e,f,g,_⟩ := legal
  refine ⟨(Replacement.Action.limited ..).mpr ⟨rfl,trivial,show (2:Nat)≠3 from by decide,show (0:Nat)<1 from by decide,?_,rfl,.inr ⟨rfl,rfl⟩⟩,h⟩
  exact ⟨a,b,c,d,e,f,g,.inr (.inl rfl)⟩

end Dogma.Redress.Nature.Clean
