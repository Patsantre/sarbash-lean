import Dogma.PackageEquivalent
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4800
namespace Dogma.Exchange.Batch.Package
open ExchangeTime.Ratio



inductive Range where
  | deferred (unpaid : Nat)
  | fixed (limit : Scale)
  | unstated
  | outside
  deriving Repr, DecidableEq

def multiply (d : Nat) (l : Limits) : Limits :=
  ⟨l.mandatory.map (·*d),l.agreed.map (·*d)⟩

def usual (c : Contract) (z : Totals) (v : Reading) (r : Remedy) : Option Nat :=
  match v,r with
  | .narrow,.suspend => none
  | .plusFull,.suspend => some (balance c z)
  | _,_ => some (unearned c z)

def ceilingAt (c : Contract) (z : Totals) (v : Reading) (r : Remedy) :=
  let l := cap c.rules r
  let d := scale c
  match (l.agreed.map (·*d)).orElse (fun _ => usual c z v r) with
  | none =>
    if l.mandatory==some 0 || price c-z.paid==0 then Range.fixed ⟨0,d⟩ else .unstated
  | some n =>
    .fixed ⟨min (balance c z) (ceiling (multiply d l) n),d⟩

def available (c : Contract) (z : Totals) (t : Moment) (v : Reading) (r : Remedy) :=
  let o := details c
  if !divisible o then Range.outside
  else if !mature o z t then .deferred (price c-z.paid)
  else if c.sequence==.advance || z.taken==size c then .fixed ⟨0,scale c⟩
  else ceilingAt c z v r

def permits (limit x : Scale) :=
  decide (0<x.numerator ∧ 0<x.denominator ∧ 0<limit.denominator ∧
    x.numerator*limit.denominator ≤ limit.numerator*x.denominator)

def Range.test (g : Range) (x : Scale) : Option Bool :=
  match g with
  | .fixed l => some (permits l x)
  | .deferred _ => some false
  | _ => none

def choice (c : Contract) (xs : Entries) (t : Moment) (v : Reading) (r : Remedy) (x : Scale) :=
  (read c xs t).bind fun z => (available c z t v r).test x

theorem enabled (c z t v r) (h : active (details c) z t) :
    available c z t v r=ceilingAt c z v r := by
  obtain ⟨d,m,s,k⟩ := h
  change c.sequence≠.advance at s
  change z.taken≠size c at k
  simp [available,d,m,s,k]

theorem direct (c z t r) (h : active (details c) z t) :
    available c z t .author r = Range.fixed
      ⟨min (balance c z) (ceiling (multiply (scale c) (cap c.rules r)) (unearned c z)),scale c⟩ := by
  rw [enabled _ _ _ _ _ h]
  cases g : (cap c.rules r).agreed <;> simp [ceilingAt,usual,Option.orElse,g,multiply,ceiling]

theorem author (c xs t z r) (a : Journal c xs t z) (h : active (details c) z t)
    (no : c.rules={}) :
    available c z t .author r=.fixed (sums c z).missingPrice := by
  rw [direct _ _ _ _ h,((value_iff a _).mp rfl).2.2.2]
  cases r <;> simp [no,cap,multiply,ceiling,Nat.min_comm]

theorem exactChoice (c xs t z r x) (a : Journal c xs t z) (h : active (details c) z t)
    (no : c.rules={}) :
    choice c xs t .author r x=some true ↔
      0<x.numerator ∧ 0<x.denominator ∧
      x.numerator*scale c ≤ (price c-z.paid)*scale c*x.denominator ∧
      x.numerator*scale c ≤ (price c*scale c-dueFor c z.taken)*x.denominator := by
  have p := (denominators a).1
  simp only [choice,(read_iff ..).mpr a,Option.bind,author _ _ _ _ _ a h no,
    ((value_iff a _).mp rfl).2.2.2,Range.test,Option.some.injEq,permits,
    decide_eq_true_eq,p,true_and]
  change _ ↔ _ ∧ _ ∧ x.numerator*scale c ≤ balance c z*x.denominator ∧
    x.numerator*scale c ≤ unearned c z*x.denominator
  rcases Nat.le_total (unearned c z) (balance c z) with d|d
  · rw [Nat.min_eq_left d]
    have y := Nat.mul_le_mul_right x.denominator d
    omega
  · rw [Nat.min_eq_right d]
    have y := Nat.mul_le_mul_right x.denominator d
    omega

theorem readings (c z t) (h : active (details c) z t) (no : c.rules={})
    (pos : z.paid<price c) :
    available c z t .narrow .suspend=.unstated ∧
    available c z t .plusFull .suspend=.fixed ⟨balance c z,scale c⟩ ∧
    available c z t .narrow .abandon=available c z t .author .abandon := by
  have b := Nat.ne_of_gt (Nat.sub_pos_of_lt pos)
  simp [enabled _ _ _ _ _ h,ceilingAt,no,cap,usual,Option.orElse,ceiling,multiply,b]

end Dogma.Exchange.Batch.Package
