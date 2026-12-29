import Dogma.DamagesLimit
import Dogma.EventKeys
set_option autoImplicit false
namespace Dogma.Injury.Selection
open Obligations.Penalty (DamagesRule)
open Redress
open Forfeit.Court.Total (Pair)

def provisional (r : DamagesRule) (fee : Nat) (damage : Option Nat) :=
  match r with
  | .offset => (fee,damage.map (·-fee))
  | .cumulative => (fee,damage)
  | .chooseLoss => (0,damage)
  | .choosePenalty | .exclusive => (fee,some 0)
theorem independent (r p d) : (provisional r p d).1=if r==.chooseLoss then 0 else p := by
  cases r <;> rfl
theorem unproved (r p) :
    (provisional r p none).2=none ↔ r=.offset ∨ r=.cumulative ∨ r=.chooseLoss := by
  cases r <;> simp [provisional]
theorem proved (r p d) : provisional r p (some d)=
    ((base .after r p d none).penalty,some (base .after r p d none).damages) := by
  cases r <;> rfl

def capOnly (e : Cap.Entry) (s : Option Cap.Law) :=
  let selected := Cap.selected e s
  let damage := if selected.any Cap.Law.actualOnly then e.actual else Cap.full e
  (damage,selected.bind Cap.Law.upper)
theorem cap (e s) :
    ceiling (capOnly e s).2 (capOnly e s).1=Cap.statutory e s := by
  unfold Cap.statutory capOnly
  cases Cap.selected e s with
  | none => rfl
  | some u =>
    cases u with
    | mk i m f a b => cases b <;> cases a <;> simp [ceiling,Option.elim,Option.any]



def live (t : Event) :=
  t.obligation.debtor != t.obligation.creditor && decide (0<t.obligation.units)

def joins (t : Event) (e : Cap.Entry) (a : Pair) :=
  Forfeit.Court.Total.same a && a.since==t.stamp && a.feeEvent==t.id && a.charge.source==t.obligation.key &&
    a.charge.deal==t.obligation.deal && a.charge.debtor==t.obligation.debtor &&
    a.charge.creditor==t.obligation.creditor && e.incident.debt==t.obligation &&
    e.incident.event==t.stamp && e.incident.kind == t.kind && t.suitable && a.loss.units==Cap.full e && live t

theorem incident (t e a) (h : joins t e a=true) :
    e.incident.debt=t.obligation ∧ e.incident.event=t.stamp ∧ e.incident.kind=t.kind ∧
      t.suitable=true := by
  simp only [joins,Bool.and_eq_true,beq_iff_eq,and_assoc] at h
  obtain ⟨_,_,_,_,_,_,_,d,m,k,s,_⟩ := h
  exact ⟨d,m,k,s⟩

theorem distinctParties (t e a) (h : joins t e a=true) :
    t.obligation.debtor≠t.obligation.creditor ∧ 0<t.obligation.units := by
  have r : live t=true := (Bool.and_eq_true _ _ |>.mp h).2
  simpa [live] using r

def read (t : Event) (a : Pair) (cut : Moment) (ps : List (Item Delivery)) :=
  let es := ps.filter fun p => t.stamp.earlier p.time
  (volume a.charge cut es,volume a.loss cut es)

def settle (v : Lock) (w : Order) (t : Event) (u s : Moment) (es : List (Item Action))
    (x : Option Source) (e : Cap.Entry) (l : Option Cap.Law) (a : Pair) (ps : List (Item Delivery)) :=
  if joins t e a && Trace.ordered ps && EventKeys.disjoint es ps then
    let values := capOnly e l
    let funds := read t a u ps
    (allowed v t u s es x).map fun r =>
      (r,remaining w r a.charge.units values.1 values.2 funds.1 funds.2)
  else []
theorem settled (v w t u s es x e l a ps r z) : (r,z) ∈ settle v w t u s es x e l a ps ↔
    joins t e a=true ∧ Trace.Admissible ps ∧ EventKeys.disjoint es ps=true ∧ r ∈ allowed v t u s es x ∧
      ∃ fee cash, Received a.charge u (ps.filter fun p => t.stamp.earlier p.time) fee ∧
        Received a.loss u (ps.filter fun p => t.stamp.earlier p.time) cash ∧
        remaining w r a.charge.units (capOnly e l).1 (capOnly e l).2 fee cash=z := by
  simp only [settle,read,Price.on,List.mem_map,Prod.mk.injEq,Trace.ordered_iff,
    ← received_iff,Bool.and_eq_true,and_assoc]
  constructor
  · rintro ⟨h,d,c,i,f,rfl,k⟩
    exact ⟨h,d,c,f,_,_,rfl,rfl,k⟩
  rintro ⟨h,d,c,f,x,y,rfl,rfl,k⟩
  exact ⟨h,d,c,_,f,rfl,k⟩

theorem separate (v w t u s es x e l a ps r z p) (h : (r,z) ∈ settle v w t u s es x e l a ps) :
    ¬(Qualifies a.charge p ∧ Qualifies a.loss p) := by
  have link := ((settled ..).mp h).1
  simp [joins,and_assoc] at link
  exact Forfeit.Court.Total.separate a p link.1
end Dogma.Injury.Selection
