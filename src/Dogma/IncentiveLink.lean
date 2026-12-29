import Dogma.IncentiveCollection
import Dogma.IncentiveGuard
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace Dogma.Injury.Selection.Incentive
open Obligations.Penalty (DamagesRule)

open Forfeit.Court.Total (Pair)
open Redress

structure Row where
  regime : DamagesRule
  duePenalty : Nat
  dueDamages : Nat
  collectible : Nat
  retained : Nat
  deriving DecidableEq

def result (gain cap : Nat) (r : DamagesRule) (z : Nat × Nat) :=
  Row.mk r z.1 z.2 (min cap (z.1+z.2)) (net gain cap (z.1+z.2))



def arithmetic (v : Lock) (w : Order) (t : Event) (u s : Moment) (es : List (Item Action))
    (x : Option Source) (e : Cap.Entry) (l : Option Cap.Law) (a : Pair)
    (ps : List (Item Delivery)) (gain cap : Nat) :=
  (settle v w t u s es x e l a ps).map fun p => result gain cap p.1 p.2

theorem arithmetic_iff (v w t u s es x e l a ps gain cap r) :
    r ∈ arithmetic v w t u s es x e l a ps gain cap ↔
    joins t e a=true ∧ Trace.Admissible ps ∧ EventKeys.disjoint es ps=true ∧
      r.regime ∈ allowed v t u s es x ∧
      ∃ fee cash, Received a.charge u (ps.filter fun p => t.stamp.earlier p.time) fee ∧
        Received a.loss u (ps.filter fun p => t.stamp.earlier p.time) cash ∧
        r=result gain cap r.regime
          (remaining w r.regime a.charge.units (capOnly e l).1 (capOnly e l).2 fee cash) := by
  rw [arithmetic,List.mem_map]
  constructor
  · rintro ⟨⟨r,z⟩,h,rfl⟩
    obtain ⟨p,q,d,f,y,n,b,g,rfl⟩ := (settled ..).mp h
    exact ⟨p,q,d,f,y,n,b,g,rfl⟩
  rintro ⟨p,q,d,f,y,n,b,g,eq⟩
  exact ⟨(r.regime,_),(settled ..).mpr ⟨p,q,d,f,y,n,b,g,rfl⟩,eq.symm⟩




def examine (v : Lock) (w : Order) (t : Event) (u s : Moment) (es : List (Item Action))
    (x : Option Source) (e : Cap.Entry) (l : Option Cap.Law) (a : Pair)
    (ps : List (Item Delivery)) (gain cap : Nat) :=
  if compatible t s es x then arithmetic v w t u s es x e l a ps gain cap else []

theorem examined (v w t u s es x e l a ps gain cap r) :
    r ∈ examine v w t u s es x e l a ps gain cap ↔
    Compatible t s es x ∧ r ∈ arithmetic v w t u s es x e l a ps gain cap := by
  rw [←compatible_iff]
  cases h : compatible t s es x <;> simp [examine,h]

theorem history_iff (v w t u s es x e l a ps gain cap r) :
    r ∈ examine v w t u s es x e l a ps gain cap ↔
    Compatible t s es x ∧ joins t e a=true ∧ Trace.Admissible ps ∧ EventKeys.disjoint es ps=true ∧
      r.regime ∈ allowed v t u s es x ∧
      ∃ fee cash, Received a.charge u (ps.filter fun p => t.stamp.earlier p.time) fee ∧
        Received a.loss u (ps.filter fun p => t.stamp.earlier p.time) cash ∧
        r=result gain cap r.regime
          (remaining w r.regime a.charge.units (capOnly e l).1 (capOnly e l).2 fee cash) := by
  rw [examined,arithmetic_iff]

theorem funds (v w t u s es x e l a ps gain cap r)
    (h : r ∈ examine v w t u s es x e l a ps gain cap) :
    r=result gain cap r.regime
      (remaining w r.regime a.charge.units (capOnly e l).1 (capOnly e l).2
       (read t a u ps).1 (read t a u ps).2) := by
  obtain ⟨_,_,_,_,_,i,j,p,q,f⟩ := (history_iff ..).mp h
  rw [←(received_iff ..).mpr p,←(received_iff ..).mpr q] at f
  exact f

theorem possibleSwitch (v w t u s es x y e l a ps gain cap low high)
    (h : low ∈ examine v w t u s es x e l a ps gain cap)
    (k : high ∈ examine v w t u s es y e l a ps gain cap)
    (f : low.regime=.offset) (q : high.regime=.cumulative) :
    (0<low.retained ∧ high.retained=0) ↔
    let due := fun (r : DamagesRule) =>
      outstanding w r a.charge.units (capOnly e l).1 (capOnly e l).2
        (read t a u ps).1 (read t a u ps).2
    due .offset<gain ∧ gain≤due .cumulative ∧ gain≤cap := by
  have m := funds _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  have n := funds _ _ _ _ _ _ _ _ _ _ _ _ _ _ k
  rw [f] at m
  rw [q] at n
  rw [m,n]
  exact switch_iff _ _ _ _

end Dogma.Injury.Selection.Incentive
