import Dogma.OneThing
set_option autoImplicit false
namespace Dogma.Plural.Active.OneThing
open JointDuty



inductive First where | demanded | delivered
  deriving Repr, DecidableEq

def next (t : Moment) := Moment.mk t.day (t.pos+1)
def letter (v : First) (l : Letter) :=
  if v == .demanded then l else {l with time:=next l.time}
def item (v : First) (x : Wire) :=
  if v == .demanded then {x with time:=next x.time} else x

def arrange (v : First) (due seen : Moment) (l : Letter) (x : Wire) (d k : Person) :=
  if l.time==x.time && due.through x.time && x.time.through seen then
    dueOn due (next seen) [letter v l] [item v x] d k
  else none

theorem dated (l : Letter) (x : Wire) (h : l.time=x.time) :
    (letter .demanded l).time.earlier (item .demanded x).time=true ∧
    (item .delivered x).time.earlier (letter .delivered l).time=true := by
  simp [letter,item,next,Moment.earlier,h]

def robust (due seen l x d k) :=
  decide (arrange .demanded due seen l x d k=some 0) &&
    decide (arrange .delivered due seen l x d k=some 0)

theorem bothOrders (due seen l x d k) : robust due seen l x d k=true ↔
    l.time=x.time ∧ due.through x.time=true ∧ x.time.through seen=true ∧
    (∀ v, dueOn due (next seen) [letter v l] [item v x] d k=some 0) := by
  have both (f : First → Prop) : (∀ v, f v) ↔ f .demanded ∧ f .delivered :=
    ⟨fun h => ⟨h _,h _⟩, fun h v => by cases v; exact h.1; exact h.2⟩
  simp only [robust,Bool.and_eq_true,decide_eq_true_eq,both,arrange]
  split <;> simp_all [and_assoc]

theorem zeroOnBoth (due seen l x d k) (h : robust due seen l x d k=true)
    (d' k' : Person) (p : d' ∈ vehicle.group.payers.ids) (q : k' ∈ vehicle.group.holders.ids) :
    robust due seen l x d' k'=true := by
  obtain ⟨time,ready,known,m⟩ := (bothOrders ..).mp h
  exact (bothOrders ..).mpr ⟨time,ready,known,fun v => everyone _ _ _ _ _ _ _ _ (m v) p q⟩

open Trials
def both (l x) := robust ⟨5,0⟩ ⟨10,5⟩ l x 11 21

theorem singleVan :
    remaining [ask21 5] [hand 10 21]=none ∧ both (ask21 5) (hand 10 21)=true ∧
    both (ask21 5) (hand 10 20)=false ∧
    arrange .demanded ⟨5,0⟩ ⟨10,5⟩ (ask21 5) (hand 10 20) 11 21=none ∧
    arrange .delivered ⟨5,0⟩ ⟨10,5⟩ (ask21 5) (hand 10 20) 11 21=some 0 ∧
    both (ask21 5) (hand 11 21)=false ∧
    both {ask21 5 with deal:=18} (hand 10 20)=true ∧
    both {ask21 5 with uid:=3} (hand 10 21)=false ∧
    both (ask21 5) (wire 3 21 1 10 5)=false ∧
    robust ⟨10,6⟩ ⟨10,6⟩ (ask21 5) (hand 10 21) 11 21=false ∧
    robust ⟨5,0⟩ ⟨10,4⟩ (ask21 5) (hand 10 21) 11 21=false := by decide
end Dogma.Plural.Active.OneThing
