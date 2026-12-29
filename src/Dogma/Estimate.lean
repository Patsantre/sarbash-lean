import Dogma.WorkReady


set_option autoImplicit false
namespace Dogma.Injury.Estimate
structure Odds where
  support : Nat
  total : Nat
  deriving DecidableEq, Repr
def valid (q : Odds) := decide (0<q.total ∧ q.support≤q.total)
def majority (q : Odds) := valid q && decide (q.total<2*q.support)
theorem more (q) : majority q=true ↔
    0<q.total ∧ q.support≤q.total ∧ q.total-q.support<q.support := by
  simp [majority,valid]; omega

def sufficient (v : Reading) (q : Odds) (reasonable : Bool) : Option Bool :=
  match v with
  | .explanation => if valid q then some (majority q) else none
  | .quotation => some reasonable
theorem boundary (q x) (h : valid q=true) :
    sufficient .explanation q x≠sufficient .quotation q x ↔
    (2*q.support>q.total ∧ x=false) ∨ (2*q.support≤q.total ∧ x=true) := by
  cases x <;> simp [sufficient,majority,h] <;> omega

structure Order where
  episode : Key
  known : Moment
  heardAll : Bool
  fair : Bool
  proportionate : Bool
  units : Nat
  deriving DecidableEq, Repr

inductive Outcome where
  | causeMissing | noLoss | unsettled | dispute
  | assess | rejectedOrder | exact (n : Nat) | approximate (n : Nat)
  deriving DecidableEq, Repr

def supported (id : Key) (y : Order) :=
  y.episode==id && y.heardAll && y.fair && y.proportionate && decide (0<y.units)
def estimate (id : Key) (s : Moment) (x : Option Order) :=
  match x.filter (fun y => y.known.through s) with
  | none => Outcome.assess
  | some y => if supported id y then .approximate y.units else .rejectedOrder

def decideClaim (id : Key) (s : Moment) (fact cause : Evidence) (amount : Nat)
    (standard : Option Bool) (r : Option Order) :=
  if fact==.conflict || cause==.conflict then Outcome.dispute
  else if fact==.no then .noLoss
  else if cause==.no then .causeMissing
  else if fact != .yes || cause != .yes then .unsettled
  else match standard with
  | none => .unsettled
  | some true => if amount>0 then .exact amount else .dispute
  | some false => estimate id s r

theorem judicial (i s r n) : estimate i s r=.approximate n ↔
    ∃ y, r=some y ∧ y.known.through s=true ∧ y.episode=i ∧ y.heardAll=true ∧
      y.fair=true ∧ y.proportionate=true ∧ 0<n ∧ y.units=n := by
  cases r with
  | none => simp [estimate,Option.filter]
  | some y =>
    cases a : y.known.through s <;> simp [estimate,Option.filter,a]
    split <;> rename_i h <;> simp [supported,and_assoc] at h
    · rcases h with ⟨p,q,w,e,u⟩
      simp [p,q,w,e]; exact fun m => m ▸ u
    constructor
    · intro impossible; contradiction
    rintro ⟨p,q,w,e,u,v⟩
    have := h p q w e; omega

theorem pending (i s r) : estimate i s r=.assess ↔
    r=none ∨ ∃ y, r=some y ∧ y.known.through s=false := by
  cases r with
  | none => simp [estimate,Option.filter]
  | some y => cases a : y.known.through s <;> cases b : supported i y <;> simp [estimate,Option.filter,a,b]

theorem causal (i s f c a r n) : decideClaim i s f c a (some false) r=.approximate n ↔
    f=.yes ∧ c=.yes ∧ estimate i s r=.approximate n := by
  cases f <;> cases c <;> simp [decideClaim]
theorem quantified (i s f c a r n) : decideClaim i s f c a (some true) r=.exact n ↔
    f=.yes ∧ c=.yes ∧ 0<a ∧ a=n := by
  cases f <;> cases c <;> cases a <;> simp [decideClaim]

theorem cannotDeny (i s a r) :
    let o := decideClaim i s .yes .yes a (some false) r
    o=.assess ∨ o=.rejectedOrder ∨ ∃ n, 0<n ∧ o=.approximate n := by
  change estimate i s r=_ ∨ _
  have eq : decideClaim i s .yes .yes a (some false) r=estimate i s r := rfl
  simp only [eq]
  cases r with
  | none => exact .inl rfl
  | some y =>
    cases h : y.known.through s
    · exact .inl (by simp [estimate,Option.filter,h])
    cases v : supported i y
    · exact .inr (.inl (by simp [estimate,Option.filter,h,v]))
    have p : 0<y.units := by simp [supported] at v; exact v.2
    exact .inr (.inr ⟨_,p,by simp [estimate,Option.filter,h,v]⟩)
end Dogma.Injury.Estimate
