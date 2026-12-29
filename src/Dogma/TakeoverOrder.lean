import Dogma.TakeoverReturn
import Dogma.SecondaryPriorityLaw



set_option autoImplicit false
namespace Dogma.Assumption.Takeover.Order
open Secondary Secondary.Means.Instant Secondary.Means.Instant.Presentation
open Secondary.Special.Priority

inductive Dates where | second | each deriving Repr,DecidableEq
structure Sources where
  norms : List Norm
  complete : Evidence
  dates : Dates
  deriving Repr,DecidableEq
def atDate (s : Sources) (b : Docket) (t : Moment) : Review := ⟨b.relation,t,s.norms,s.complete⟩
def General (r : Review) := Complete r ∧ ¬∃ n,Displaces r n
def Applies (s : Sources) (b : Docket) (t : Moment) :=
  General (atDate s b t) ∧ (s.dates=.each → General (atDate s b b.history.request.time))

inductive Stage where | first | second deriving Repr,DecidableEq
inductive Decision (α : Type) where
  | ordinary (outcome : α)
  | special (step : Stage) (n : Norm)
  | unresolved (step : Stage)
  deriving Repr,DecidableEq

def test {α : Type} (i : Stage) (r : Review) (next : Decision α) : Decision α :=
  match select r with
  | some .ordinary => next
  | some (.special n) => .special i n
  | none => .unresolved i
def screen {α : Type} (s : Sources) (b : Docket) (t : Moment) (ordinary : α) :=
  let second := test .second (atDate s b t) (.ordinary ordinary)
  if s.dates=.each then test .first (atDate s b b.history.request.time) second else second

theorem gate {α : Type} (i r) (next : Decision α) (x) :
    test i r next=.ordinary x ↔ General r ∧ next=.ordinary x := by
  unfold General;rw [←usual]
  cases h : select r with
  | none => simp [test,h]
  | some o => cases o <;> simp [test,h]
theorem procedure {α : Type} (s b t) (u z : α) :
    screen s b t u=.ordinary z ↔ Applies s b t ∧ u=z := by
  by_cases p : s.dates=.each <;> simp [screen,p,gate,Applies,and_assoc,and_left_comm,and_comm]
theorem statutory {α : Type} (i r) (next : Decision α) (n : Norm)
    (h : test i r next=.special i n) (k : next≠.special i n) :
    Displaces r n ∧ ∀ m, Displaces r m → m=n := by
  apply authorized
  cases q : select r with
  | none => simp [q,test] at h
  | some o => cases o <;> simp_all [test]

def question (x : Case) (s : Sources) (v : View) (b : Docket) (d : Presentation.Demand) (e : Evidence) :=
  if belongs x b d.time then some (screen s b d.time (Prefix.reviewAt v b d e)) else none

def reply (x : Case) (s : Sources) (v : Warning.Horizon) (p : Triangle.Payment)
    (a : Triangle.Notice.File) (g : Return.Grounding)
    (q : Triangle.Opposition.Request) (m : Triangle.Opposition.Objection) :=
  if belongs x p.x.file p.x.demand.time && Return.unchanged x p q then
    some (screen s p.x.file p.x.demand.time (Return.ask x v p a g q m)) else none

theorem generalDemand (x s v b d e z) :
    question x s v b d e=some (.ordinary (some z)) ↔
    Applies s b d.time ∧ consider x v b d e=some z := by
  cases h : belongs x b d.time <;> simp [question,procedure,consider,h]

theorem generalReply (x s v p a g q m z) :
    reply x s v p a g q m=some (.ordinary (some z)) ↔
    Applies s p.x.file p.x.demand.time ∧ Return.ask x v p a g q m=some z := by
  cases h : belongs x p.x.file p.x.demand.time <;>
    cases g1 : Return.unchanged x p q <;> simp [reply,procedure,Return.ask,Return.proper,h,g1]

end Dogma.Assumption.Takeover.Order
