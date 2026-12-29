import Dogma.RecoveryLink



set_option autoImplicit false
namespace Dogma.Redress.Release.Worth.Ending
open Exchange.Batch (Entries seen)
open Delay
structure Act where
  c : Case
  b : Buy
  cause : Evidence
  notice : Option (Item Refusal)
  deriving Repr,DecidableEq

def question (a : Act) : Sign.Inquiry :=
  let x := opinion a.c.facts a.b
  {x with causal:=a.cause,letter:=a.notice.map (·.what)}

def proper (a : Act) (ys : Entries) (t : Moment) :=
  a.notice.all fun r => !r.time.through t ||
    (r.deal==r.what.deal && r.what.received==r.time && a.b.deal.agreed.earlier r.time &&
    (seen ys t).all fun e => e.uid != r.uid && e.time != r.time)

def decision (a : Act) (ys : Entries) (t : Moment) :=
  a.c.facts.buy==some a.b && proper a ys t &&
    (a.notice.any fun r => r.time.through t) && Sign.documented (question a) t

def Effective (a : Act) (ys : Entries) (t : Moment) (r : Item Refusal) :=
  a.notice=some r ∧ a.c.facts.buy=some a.b ∧ r.time.through t=true ∧
    r.deal=r.what.deal ∧ r.what.received=r.time ∧ a.b.deal.agreed.earlier r.time=true ∧
    (∀ e∈seen ys t,e.uid≠r.uid ∧ e.time≠r.time) ∧
    Sign.reason (question a) t=.yes ∧ Need.option (Sign.frame (question a)) t=true ∧
    reject .exclusion (question a).c ⟨0,(question a).c.debt.units⟩ a.b.deal.agreed t r.what=true

theorem given (a ys t) : decision a ys t=true ↔ ∃ r, Effective a ys t r := by
  cases w : a.notice with
  | none => simp [decision,w,Option.any,Effective]
  | some r =>
    have j : (question a).letter=some r.what := by simp [question,w]
    have k : (question a).d=a.b.deal := rfl
    cases h : r.time.through t <;>
      simp [decision,proper,w,h,Option.all,Option.any,Sign.exercised,j,k,Effective,
        List.all_eq_true,and_assoc]

def residual (a : Act) (ys : Entries) (t : Moment) :=
  let x := question a
  if decision a ys t then afterLetter x.c (Need.title (Sign.frame x)) t else x.c

theorem ends (a ys t r) (g : Effective a ys t r) (n : Nat)
    (i : n<a.c.facts.o.lot.units) (d : Moment) :
    openAt (residual a ys t) n d=true ↔ d.earlier r.time=true := by
  have h := (given ..).mpr ⟨r,g⟩
  obtain ⟨w,_,_,_,u,_,_,_,k,b⟩ := g
  let x := question a
  let f := Need.title (Sign.frame x)
  have j : f.letter=some r.what := by simp [f,Need.title,Sign.frame,x,question,w]
  have actual : used x.c f t=true :=
    (used_iff ..).mpr ⟨(Bool.and_eq_true ..).mp k |>.2, r.what,j,b⟩
  have nowOpen : openAt x.c n d=true := by simp [x,question,opinion,calendar,first,openAt,i]
  have member : f.portion.covers n=true := by
    simp [f,Need.title,Sign.frame,x,question,opinion,calendar,first,Part.covers,i]
  rw [residual];dsimp only;rw [if_pos h]
  change openAt (afterLetter x.c f t) n d=true ↔ _
  simp only [afterLetter,actual,if_true,j]
  rw [remaining]
  have z : reject .exclusion x.c f.portion f.lost.occurred t r.what=true := b
  simp [z,member,nowOpen,u]




def bar (i : Inference) (a : Act) (ys : Entries) (t : Moment) :=
  coverEnds i (Sign.reason (question a) t==.yes) (decision a ys t)




def withCause (a : Act) (b : Bool) :=
  {a with cause:=if b then .yes else .no}

def path (i : Inference) (a : Act) (ys : Entries) (t : Moment) (m : Reading) (v : Direction) :=
  if a.c.facts.buy==some a.b && proper a ys t then
    a.cause.options.bind fun b =>
      (decideAll a.c ys t m v).map fun z => (z,!bar i (withCause a b) ys t && z.canAsk)
  else []

theorem obtainable (i a ys t m v z p) : (z,p) ∈ path i a ys t m v ↔
    a.c.facts.buy=some a.b ∧ proper a ys t=true ∧ z∈decideAll a.c ys t m v ∧
    ∃ b, a.cause.allows b=true ∧ (!bar i (withCause a b) ys t && z.canAsk)=p := by
  unfold path
  split <;> rename_i e <;> simp [Bool.and_eq_true] at e
  · simp only [e.1,e.2,true_and,Dogma.Joint.collect,List.mem_map,Prod.mk.injEq,
      Evidence.option_iff]
    constructor
    · rintro ⟨b,g,k,w,rfl,rfl⟩
      exact ⟨w,b,g,rfl⟩
    · rintro ⟨w,b,g,rfl⟩
      exact ⟨b,g,z,w,rfl,rfl⟩
  · simp only [List.not_mem_nil,false_iff]
    rintro ⟨g,h,_⟩
    exact Bool.noConfusion ((e g).symm.trans h)

theorem cause (a ys t) (h : decision a ys t=true) : a.cause=.yes := by
  obtain ⟨r,_,_,_,_,_,_,_,_,g,_⟩ := (given ..).mp h
  exact ((Need.acquired ..).mp g).2.2.1

theorem cannot (i a ys t m v z) (h : decision a ys t=true) :
    (z,true) ∉ path i a ys t m v := by
  intro k
  obtain ⟨_,_,_,b,g,l⟩ := (obtainable ..).mp k
  have q := cause _ _ _ h
  rw [q] at g
  have p : b=true := g
  have j : withCause a b=a := by simp [withCause,p,←q]
  rw [j] at l
  simp [bar,coverEnds,h] at l

end Dogma.Redress.Release.Worth.Ending
