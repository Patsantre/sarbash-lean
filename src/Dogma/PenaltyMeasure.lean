import Dogma.PenaltyValue
import Dogma.EventKeys



set_option autoImplicit false
namespace Dogma.Forfeit.Value
structure Line where
  loss : Key
  price : Appraisal

def accepted (c : Key) (p : Appraisal) :=
  p.coin==c && p.evidence==.yes && decide (0<p.quantity)
def total : List Line → Nat
  | [] => 0
  | p::ps => p.price.worth+total ps
def measure (c : Key) (xs : List Line) :=
  if EventKeys.distinct (xs.map Line.loss) && xs.all (fun p => accepted c p.price) then
    some (total xs) else none
theorem measured (c xs n) : measure c xs=some n ↔
    EventKeys.Unique (xs.map Line.loss) ∧
    (∀ p ∈ xs, p.price.coin=c ∧ p.price.evidence=.yes ∧ 0<p.price.quantity) ∧ total xs=n := by
  simp [measure,EventKeys.distinct_iff,accepted,List.all_eq_true,and_assoc]



structure Comparison where
  atMost : Nat
  gap : Nat
  surplus : Nat
  deriving DecidableEq
def position (n z : Nat) : Comparison := ⟨min n z,z-n,n-z⟩
def check (u v) (a : Title) (d : Day) (s : Moment) (c : Key) (xs : List Line) :=
  let r := a.chosen.tariff
  if status u v a d s=.yes ∧ a.countervalue=.money c ∧
      0<r.fine ∧ r.dailyBps=0 ∧ r.totalCap=none then
    (measure c xs).map (position r.fine)
  else none

theorem details (u v a d s c xs t) : check u v a d s c xs=some t ↔
    status u v a d s=.yes ∧ a.countervalue=.money c ∧
    0<a.chosen.tariff.fine ∧ a.chosen.tariff.dailyBps=0 ∧ a.chosen.tariff.totalCap=none ∧
    ∃ n, measure c xs=some n ∧ position a.chosen.tariff.fine n=t := by
  cases e : measure c xs <;> simp [check,e,and_assoc]
theorem conservation (u v a d s c xs t) (h : check u v a d s c xs=some t) :
    t.atMost+t.gap=total xs ∧ t.atMost+t.surplus=a.chosen.tariff.fine ∧
    (t.gap=0 ∨ t.surplus=0) := by
  obtain ⟨_,_,_,_,_,z,p,rfl⟩ := (details ..).mp h
  have e := ((measured ..).mp p).2.2
  simp [position];omega
theorem substitute (u v a d s c xs ys) (g : measure c xs=measure c ys) :
    check u v a d s c xs=check u v a d s c ys := by simp only [check,g]
end Dogma.Forfeit.Value
