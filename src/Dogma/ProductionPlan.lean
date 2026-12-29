import Dogma.WorkReady



set_option autoImplicit false
namespace Dogma.Injury.Production.Plan
open Obligations.Damages (Trading)

def run (s : Moment) (xs : List Pact) (ys : List Asset) : Slot → List Moment → Bool
  | z, [] => capable z s xs ys
  | z, m::ms => capable {z with stop:=m} s xs ys && run s xs ys {z with start:=m} ms

inductive Covers (s : Moment) (xs : List Pact) (ys : List Asset) : Slot → List Moment → Prop
  | endAt {z a} : a ∈ ys → accessible z s xs a=true → Covers s xs ys z []
  | step {z : Slot} {m ms a} : a ∈ ys → accessible {z with stop:=m} s xs a=true →
      Covers s xs ys {z with start:=m} ms → Covers s xs ys z (m::ms)

theorem covered (s xs ys z ms) : run s xs ys z ms=true ↔ Covers s xs ys z ms := by
  constructor
  · induction ms generalizing z with
    | nil =>
      simp only [run,capable,List.any_eq_true]
      rintro ⟨a,m,v⟩
      exact .endAt m v
    | cons m ms ih =>
      rw [run,Bool.and_eq_true,capable,List.any_eq_true]
      rintro ⟨⟨a,p,v⟩,w⟩
      exact .step p v (ih _ w)
  intro h
  induction h with
  | endAt p q => exact (List.any_eq_true ..).mpr ⟨_,p,q⟩
  | step p q _ ih =>
    rw [run,Bool.and_eq_true,capable,List.any_eq_true]
    exact ⟨⟨_,p,q⟩,ih⟩

def tick (d : Moment) : Moment := ⟨d.day,d.pos+1⟩
def unit (z : Slot) (d : Moment) := {z with start:=d,stop:=tick d}
def during (z : Slot) (d : Moment) := z.start.through d && d.earlier z.stop

theorem one (s xs ys z d) (h : capable z s xs ys=true) (p : during z d=true) :
    capable (unit z d) s xs ys=true := by
  obtain ⟨a,m,_,t,l,b,o,e,r,j,g⟩ := (source ..).mp h
  simp only [during,Bool.and_eq_true,Moment.through_iff,Moment.before_iff] at p
  simp only [Moment.through_iff] at t l b
  apply (source ..).mpr
  refine ⟨a,m,?_,?_,?_,?_,o,e,r,j,?_⟩
  · simp [unit,tick,Moment.before_iff]
  · simp only [unit,tick,Moment.through_iff]; omega
  · simp only [unit,Moment.through_iff]; omega
  · simp only [unit,tick,Moment.through_iff]; omega
  · rcases g with k | ⟨q,mem,i,u,w,x,y,v,f,c⟩
    · exact .inl k
    · simp only [Moment.through_iff] at x y
      exact .inr ⟨q,mem,i,u,w,by simp only [unit,Moment.through_iff]; omega,
        by simp only [unit,tick,Moment.through_iff]; omega,v,f,c⟩

theorem continuity (s xs ys z ms d) (h : run s xs ys z ms=true) (p : during z d=true) :
    capable (unit z d) s xs ys=true := by
  induction ms generalizing z with
  | nil => exact one _ _ _ z _ h p
  | cons m ms ih =>
    rw [run,Bool.and_eq_true] at h
    rw [during,Bool.and_eq_true] at p
    by_cases e : d.earlier m=true
    · exact one _ _ _ {z with stop:=m} d h.1 ((Bool.and_eq_true ..).mpr ⟨p.1,e⟩)
    · have u : m.through d=true := by
        rw [Moment.before_iff] at e
        rw [Moment.through_iff]; omega
      exact ih {z with start:=m} h.2 ((Bool.and_eq_true ..).mpr ⟨u,p.2⟩)

def gap (s xs ys z d) := during z d && z.stop.through s && !capable (unit z d) s xs ys

theorem excludes (s xs ys z d) (g : gap s xs ys z d=true) :
    ∀ ms, ¬ Covers s xs ys z ms := by
  simp only [gap,Bool.and_eq_true] at g
  intro ms h
  have u := continuity _ _ _ _ _ d ((covered ..).mpr h) g.1.1
  simp [u] at g

inductive Assessment where
  | supported (amount : Nat) | prevented (atTime : Moment) | unresolved
  deriving Repr, DecidableEq

def evaluate (z s xs ys ms) (complete : Bool) (d : Moment) (t : Trading) :=
  if run s xs ys z ms then Assessment.supported t.shortfall
  else if complete && gap s xs ys z d then .prevented d else .unresolved

theorem positive (z s xs ys ms c d t n) :
    evaluate z s xs ys ms c d t=.supported n ↔ Covers s xs ys z ms ∧
      Value.reaches t n ∧ ∀ k, Value.reaches t k → n ≤ k := by
  rw [←Value.exact,←covered]
  cases h : run s xs ys z ms <;> simp [evaluate,h] <;> split <;> simp

theorem negative (z s xs ys ms c d t) :
    evaluate z s xs ys ms c d t=.prevented d ↔
      c=true ∧ gap s xs ys z d=true ∧ ∀ cs, ¬ Covers s xs ys z cs := by
  constructor
  · unfold evaluate
    split
    · simp
    split
    · rename_i e
      rw [Bool.and_eq_true] at e
      exact fun _ => ⟨e.1,e.2,excludes _ _ _ _ _ e.2⟩
    · simp
  rintro ⟨rfl,g,q⟩
  have h : run s xs ys z ms ≠ true := fun e => q ms ((covered ..).mp e)
  simp [evaluate,h,g]

namespace Trials
open Redress.Fault.Trials (day)
open Dogma.Injury.Production.Trials (job ally lathe business)
def own := {lathe with holder:=5,untilTime:=day 4}
def next := {lathe with fromTime:=day 4}
def late := {next with fromTime:=⟨4,1⟩}
def order (ys xs cs c) := evaluate job (day 7) xs ys cs c (day 4) business

theorem joins :
    order [own,next] [ally] [day 4] false=.supported 30 ∧
    order [next,own] [ally] [day 4,day 5] true=.supported 30 ∧
    order [own,next] [ally] [] true=.unresolved ∧
    order [own,next] [ally] [day 4,day 4] true=.unresolved ∧
    order [own,next] [ally] [day 5,day 4] true=.unresolved ∧
    order [lathe] [ally] [] true=.supported 30 ∧
    order [own,late] [ally] [day 4] true=.prevented (day 4) ∧
    order [own,late] [ally] [day 4] false=.unresolved ∧
    order [own,next] [] [day 4] true=.prevented (day 4) ∧
    order [own,next] [{ally with signed:=⟨4,1⟩}] [day 4] true=.prevented (day 4) ∧
    order [own,next] [{ally with expires:=day 5}] [day 4] true=.unresolved ∧
    order [own,{next with equipment:=12}] [ally] [day 4] true=.prevented (day 4) ∧
    order [own,{next with operable:=false}] [ally] [day 4] true=.prevented (day 4) ∧
    order [own,{next with accepted:=false}] [ally] [day 4] false=.unresolved := by decide
end Trials
end Dogma.Injury.Production.Plan
