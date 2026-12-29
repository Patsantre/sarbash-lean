import Dogma.Batch




set_option autoImplicit false
namespace Dogma.Exchange.Batch

inductive Reading where | author | narrow | plusFull
  deriving Repr, DecidableEq
inductive Position where
  | deferred (unpaid : Nat)
  | fixed (extent : Nat)
  | unstated
  | outside
  deriving Repr, DecidableEq

def rule (v : Reading) (r : Remedy) (o : Order) (z : Totals) : Option Nat :=
  match v,r with
  | .narrow,.suspend => none
  | .plusFull,.suspend => some (openPrice o z)
  | _,_ => some (deficiency o z)

def protect (v : Reading) (r : Remedy) (o : Order) (z : Totals) (t : Moment) :=
  if !divisible o then Position.outside
  else if !mature o z t then .deferred (openPrice o z)
  else if o.sequence == .advance || z.taken == o.lot.units then .fixed 0
  else
    let l := cap o.rules r
    match l.agreed.orElse (fun _ => rule v r o z) with
    | none =>
      if l.mandatory==some 0 || openPrice o z==0 then .fixed 0 else .unstated
    | some n => .fixed (min (openPrice o z) (ceiling l n))

def view (v : Reading) (r : Remedy) (o : Order) (xs : Entries) (t : Moment) :=
  (totals o xs t).map (fun z => protect v r o z t)

theorem reading_iff (v : Reading) (r : Remedy) (o : Order) (xs : Entries) (t : Moment) (a : Position) :
    view v r o xs t = some a ↔ Compatible o xs t ∧ ∃ z : Totals, Received o.lot t xs z.taken ∧
      Received o.cash t xs z.paid ∧ protect v r o z t = a := by
  unfold view
  have applyMap (x : Option Totals) (f : Totals → Position) :
      x.map f = some a ↔ ∃ z, x = some z ∧ f z = a := by cases x <;> simp
  rw [applyMap]
  simp only [totals_iff,and_assoc]
  constructor
  · rintro ⟨z,h,x,y,p⟩; exact ⟨h,z,x,y,p⟩
  · rintro ⟨h,z,x,y,p⟩; exact ⟨z,h,x,y,p⟩

theorem deferred_iff (v : Reading) (r : Remedy) (o : Order) (z : Totals) (t : Moment) (n : Nat) :
    protect v r o z t = .deferred n ↔ divisible o = true ∧ mature o z t = false ∧
      openPrice o z = n := by
  unfold protect
  cases divisible o <;> cases mature o z t <;> simp
  split
  · simp
  · split <;> try simp
    split <;> simp

def active (o : Order) (z : Totals) (t : Moment) :=
  divisible o = true ∧ mature o z t = true ∧ o.sequence ≠ .advance ∧ z.taken ≠ o.lot.units

theorem author_limit (r : Remedy) (o : Order) (z : Totals) (t : Moment) (h : active o z t) :
    protect .author r o z t =
      .fixed (min (openPrice o z) (ceiling (cap o.rules r) (deficiency o z))) := by
  obtain ⟨a,b,c,d⟩ := h
  simp [protect,a,b,c,d,rule]
  unfold ceiling
  cases (cap o.rules r).agreed <;> simp [Option.orElse]

theorem extent_iff (r : Remedy) (o : Order) (z : Totals) (t : Moment)
    (h : active o z t) (n : Nat) :
    (∃ extent, protect .author r o z t = .fixed extent ∧ n ≤ extent) ↔
     n ≤ openPrice o z ∧ n ≤ (cap o.rules r).agreed.getD (deficiency o z) ∧
     ∀ k, (cap o.rules r).mandatory = some k → n ≤ k := by
  rw [author_limit _ _ _ _ h]
  simp [Nat.le_min,ceiling_iff]

theorem quoted (o : Order) (z : Totals) (t : Moment) (h : active o z t)
    (d : o.rules = {}) (left : 0<openPrice o z) :
    protect .narrow .suspend o z t = .unstated ∧
    protect .plusFull .suspend o z t = .fixed (openPrice o z) ∧
    protect .narrow .abandon o z t = .fixed (min (openPrice o z) (deficiency o z)) := by
  obtain ⟨a,b,c,e⟩ := h
  simp [protect,a,b,c,e,d,rule,cap,Option.orElse,ceiling,Nat.ne_of_gt left]

theorem narrow_iff (o : Order) (z : Totals) (t : Moment) (h : active o z t) :
    protect .narrow .suspend o z t=.unstated ↔
      o.rules.suspend.agreed=none ∧ o.rules.suspend.mandatory≠some 0 ∧ 0<openPrice o z := by
  obtain ⟨a,b,c,d⟩ := h
  cases x : o.rules.suspend.agreed <;> simp [protect,a,b,c,d,rule,cap,x,Option.orElse]
  intro _
  omega

theorem compensation (o : Order) (xs : Entries) (t : Moment) (z : Totals)
    (h : totals o xs t = some z) :
    openPrice o z - min (openPrice o z) (deficiency o z) = acceptedValue o z - z.paid := by
  obtain ⟨u,v⟩ := parts o xs t z h
  omega

structure Effect where
  kept : Nat
  postponed : Nat
  extinguished : Nat
  deriving Repr, DecidableEq

def exercise (r : Remedy) (unpaid amount : Nat) : Effect :=
  match r with
  | .suspend => ⟨unpaid-amount,amount,0⟩
  | .abandon => ⟨unpaid-amount,0,amount⟩

theorem split_effect (r : Remedy) (o : Order) (z : Totals) (t : Moment) (h : active o z t)
    (n : Nat) (w : ∃ extent, protect .author r o z t = .fixed extent ∧ n ≤ extent) :
    let e := exercise r (openPrice o z) n
    e.kept + e.postponed + e.extinguished = openPrice o z ∧
    (r = .suspend → e.extinguished = 0) ∧ (r = .abandon → e.postponed = 0) := by
  have b := ((extent_iff _ _ _ _ h _).mp w).1
  cases r <;> simp [exercise] <;> omega

end Dogma.Exchange.Batch
