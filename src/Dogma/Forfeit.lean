import Dogma.CreditorInterestTrials
import Obligations.Penalty


set_option autoImplicit false
namespace Dogma.Forfeit
open Redress
open Obligations.Penalty (Tariff Selected Origin)
inductive Trigger where
  | any | missing | quality | abstain | delay
  deriving DecidableEq, Repr

structure Title where
  obligation : Bond
  cause : Trigger
  effective : Moment
  expires : Option Moment
  countervalue : Object
  chosen : Selected
  deriving DecidableEq

structure Day where
  file : Fault.File
  base : Nat
  late : Bool
  deriving DecidableEq

def matchesBreach (g : Trigger) (k : Breach) (late : Bool) :=
  match g with
  | .any => k != Breach.none
  | .missing => k==Breach.missing
  | .quality => k==Breach.defective
  | .abstain => k==Breach.forbidden
  | .delay => k==Breach.missing && late

def Kind (g : Trigger) (k : Breach) (late : Bool) : Prop :=
  match g with
  | .any => k≠.none
  | .missing => k=.missing
  | .quality => k=.defective
  | .abstain => k=.forbidden
  | .delay => k=.missing ∧ late=true

theorem kind (g k l) : matchesBreach g k l=true ↔ Kind g k l := by
  cases g <;> simp [matchesBreach,Kind]

def applies (a : Title) (p : Day) (t : Moment) :=
  let i := p.file.breach
  a.obligation==i.debt && a.effective.through i.event && a.expires.all (i.event.earlier ·) &&
    i.event.through t && Foreign.money a.countervalue && matchesBreach a.cause i.kind p.late

def Covered (a : Title) (p : Day) (t : Moment) :=
  let i := p.file.breach
  a.obligation=i.debt ∧ i.event.inside a.effective t=true ∧
  (∀ z, a.expires=some z → i.event.earlier z=true) ∧
  (∃ coin, a.countervalue=.money coin) ∧ Kind a.cause i.kind p.late

theorem applies_iff (a p t) : applies a p t=true ↔ Covered a p t := by
  cases h : a.expires <;>
    simp [Covered,applies,h,Moment.inside,Foreign.money_iff,kind,and_assoc,and_left_comm,and_comm]

def status (u v) (a : Title) (p : Day) (t : Moment) :=
  if applies a p t then Fault.liable (Fault.resolve u v p.file t) else Evidence.no
theorem right (u v a p t) : status u v a p t=.yes ↔
    Covered a p t ∧ Fault.liable (Fault.resolve u v p.file t)=.yes := by
  rw [← applies_iff]
  cases h : applies a p t <;> simp [status,h]

def pair (u v a p t) (x : Loss) := (status u v a p t, Fault.award u v p.file t x)
theorem independent (u v a p t x y) :
    (pair u v a p t x).1=(pair u v a p t y).1 := rfl
theorem both (u v a p t x b) : pair u v a p t x=(.yes,some b) ↔
    Covered a p t ∧ Fault.liable (Fault.resolve u v p.file t)=.yes ∧
    Redress.Interest p.file.breach t x ∧ x.id≠p.file.breach.debt.key ∧
    newDuty p.file.breach x=b := by
  simp [pair,right,Fault.attach,and_assoc]

def units (c : Delay.Calendar) (s : Moment) :=
  (throughZero c.debt.units).filter (fun i => Delay.lateDebt c i s)
theorem units_iff (c s i) : i ∈ units c s ↔ Delay.lateDebt c i s=true := by
  simp [units,List.mem_filter,throughZero_iff]
  intro late
  have h := (Delay.debtor_iff ..).mp late
  have b : i < c.debt.units := by
    have z := h.1
    simp [Delay.openAt] at z
    exact z.1
  exact Nat.le_of_lt b

def daily (c : Delay.Calendar) (f : Fault.File) (s : Moment) :=
  let n := (units c s).length
  let i := Incident.mk c.debt s (if n==0 then .none else .missing)
  Day.mk {f with breach:=i} n (n != 0)

theorem actual (c f s) :
    (daily c f s).late=true ↔ ∃ i, Delay.lateDebt c i s=true := by
  change ((units c s).length != 0) = true ↔ ∃ i, Delay.lateDebt c i s=true
  simp only [← units_iff]
  cases units c s with
  | nil => simp
  | cons x xs =>
    constructor
    · exact fun _ => ⟨x,by simp⟩
    · intro; simp

def account (a : Tariff) (n : Nat) := a.fine*10000+n*a.dailyBps
theorem uncapped (f r x) :
    (Tariff.mk f r none).scaledAt x=10000*f+r*x := by
  simp [Tariff.scaledAt,Nat.mul_comm]
theorem flat (f c x y) :
    (Tariff.mk f 0 c).scaledAt x=(Tariff.mk f 0 c).scaledAt y := by
  simp [Tariff.scaledAt]
theorem limit (f r c x z) :
    (Tariff.mk f r (some c)).scaledAt x=z ↔
      z≤c*10000 ∧ z≤f*10000+x*r ∧ (z=c*10000 ∨ z=f*10000+x*r) := by
  simp only [Tariff.scaledAt,Option.elim]
  omega

theorem rise (t : Tariff) (x y : Nat) (p : x<y) (h : 0<t.dailyBps) :
    t.scaledAt x<t.scaledAt y ↔ ∀ c, t.totalCap=some c → account t x<c*10000 := by
  have g := Nat.mul_lt_mul_of_pos_right p h
  cases e : t.totalCap <;> simp [Tariff.scaledAt,e,account] <;> omega
end Dogma.Forfeit
