import Dogma.PenaltySchedule



set_option autoImplicit false
namespace Dogma.Forfeit.Period.Fixed
open Redress

structure Terms where
  title : Title
  grid : Calendar
  price : Nat

structure Story where
  late : Delay.Calendar
  cut : Moment
  view : Fault.View
  strength : Fault.Strength
  proof : Nat → Fault.File

def edgeDay (s : Story) (n : Nat) : Moment := ⟨s.late.due.day+1+n,0⟩
def history (x : Terms) (s : Story) : History :=
  ⟨x.title,s.late.due.day+1,s.cut,s.view,s.strength,fun d => daily s.late (s.proof d) ⟨d,0⟩⟩
def clause (x : Terms) (s : Story) : Condition :=
  ⟨x.title,x.grid,s.late.debt.units⟩
def unbroken (s : Story) (n : Nat) :=
  n==0 || (throughZero s.late.debt.units).all (fun i =>
    decide (i≥s.late.debt.units) ||
      Delay.continuous .exclusion s.late i (edgeDay s 0) (edgeDay s n))

theorem full (s n) : unbroken s n=true ↔
    n=0 ∨ ∀ i, i<s.late.debt.units →
      Delay.continuous .exclusion s.late i (edgeDay s 0) (edgeDay s n)=true := by
  simp only [unbroken,Bool.or_eq_true,beq_iff_eq,List.all_eq_true,throughZero_iff,decide_eq_true_eq]
  apply or_congr_right
  constructor
  · exact fun p i h => (p i (by omega)).resolve_left (by omega)
  · intro p i _
    by_cases h : i<s.late.debt.units
    · exact .inr (p i h)
    exact .inl (by omega)

theorem noPause (s n) (u : unbroken s n=true) (d : 0<n)
    (i) (h : i<s.late.debt.units) (t) (a : (edgeDay s 0).through t=true)
    (b : t.earlier (edgeDay s n)=true) : Delay.paused s.late i t=false := by
  have r := ((full ..).mp u |>.resolve_left (by omega)) i h
  simp only [Delay.continuous,Bool.and_eq_true,Bool.not_eq_true'] at r
  cases p : Delay.paused s.late i t
  · rfl
  have e := (Delay.overlap s.late i _ _ r.1.1.1.1).mpr ⟨t,a,b,p⟩
  simp [e] at r

def valid (x : Terms) (s : Story) (w : Choice) (n : Nat) :=
  x.title.obligation==s.late.debt && x.title.chosen.tariff.dailyBps==0 &&
    decide (0<x.price) && (edgeDay s n).through s.cut && unbroken s n &&
    Period.valid (clause x s) (history x s) w n
def Applicable (x : Terms) (s : Story) (w : Choice) (n : Nat) :=
  x.title.obligation=s.late.debt ∧ x.title.chosen.tariff.dailyBps=0 ∧
    0<x.price ∧ (edgeDay s n).through s.cut=true ∧
    (n=0 ∨ ∀ i, i<s.late.debt.units →
      Delay.continuous .exclusion s.late i (edgeDay s 0) (edgeDay s n)=true) ∧
    Fits (clause x s) (history x s) w n
theorem valid_iff (x s w n) : valid x s w n=true ↔ Applicable x s w n := by
  simp [valid,Applicable,full,Period.valid_iff,and_assoc]

def payable (x : Terms) (k : Nat) :=
  (x.title.chosen.tariff.totalCap).elim (k*x.price) (fun t => min (k*x.price) t)
def assess (x : Terms) (s : Story) (w : Choice) (v : Use) (n : Nat) :=
  if valid x s w n then some (payable x (count v x.grid n)) else none

theorem formula (x s w v n a) : assess x s w v n=some a ↔
    Applicable x s w n ∧ ∃ k, Charged v x.grid n k ∧ payable x k=a := by
  simp [assess,valid_iff,←earned]

theorem growth (x : Terms) (s w v n m p q) (h : n≤m)
    (a : assess x s w v n=some p) (b : assess x s w v m=some q) :
    p≤q ∧ (p<q ↔ count v x.grid n<count v x.grid m ∧
      ∀ t, x.title.chosen.tariff.totalCap=some t → count v x.grid n*x.price<t) := by
  obtain ⟨pa,k,e,rfl⟩ := (formula ..).mp a
  obtain ⟨_,l,f,rfl⟩ := (formula ..).mp b
  rw [←(earned ..).mpr e,←(earned ..).mpr f]
  have u := monotone v x.grid n m h
  have j := Nat.mul_le_mul_right x.price u
  have step : count v x.grid n*x.price<count v x.grid m*x.price ↔
      count v x.grid n<count v x.grid m := by
    constructor
    · intro r
      by_cases g : count v x.grid n=count v x.grid m
      · simp [g] at r
      omega
    · exact fun r => Nat.mul_lt_mul_of_pos_right r pa.2.2.1
  cases c : x.title.chosen.tariff.totalCap with
  | none => simpa [payable,c,Option.elim] using And.intro j step
  | some t =>
    simp only [payable,c,Option.elim,Option.some.injEq,forall_eq']
    omega

def fits (x : Terms) (s : Story) (ws : List (Choice × Use)) (rows : List Row) :=
  ws.any (fun p => rows.all (fun e => assess x s p.1 p.2 e.1==some e.2))
theorem joint (x s ws rows) : fits x s ws rows=true ↔
    ∃ p ∈ ws, ∀ e ∈ rows, Applicable x s p.1 e.1 ∧
      ∃ k, Charged p.2 x.grid e.1 k ∧ payable x k=e.2 := by
  simp [fits,List.any_eq_true,List.all_eq_true,formula]
end Dogma.Forfeit.Period.Fixed
