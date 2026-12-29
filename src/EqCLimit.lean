import Obligations.AssumedSecurity
import Guarantees
import Lean

set_option autoImplicit false
namespace Compare.C

open Obligations.Surety
open Life.Model (Estimate)

structure Policy where
  debt : Nat
  id : Nat
  who : Nat
  creditor : Nat
  surety : Nat
  issued : Nat
  limit : Nat
  sub : Bool
  deriving Repr, DecidableEq

def Policy.Separate (k : Policy) : Prop :=
  k.who ≠ k.surety ∧ k.creditor ≠ k.surety ∧ k.creditor ≠ k.who

def Policy.route (k : Policy) : Route :=
  if k.sub then .subsidiary else .solidary

def Policy.terms (k : Policy) : Terms Nat Nat :=
  { id := k.id, debtor := k.who, creditor := k.creditor, surety := k.surety,
    formation := .writtenAgreement, scope := .specified k.debt, effectiveFrom := k.issued,
    covers := fun c => c == .principal, route := k.route, totalPaymentLimit := some k.limit }

def Policy.due (k : Policy) (n : Nat) (f : DemandFacts) : Debt Nat Nat :=
  ⟨k.debt,k.who,k.creditor,n,{},f⟩

abbrev Journal := List (Receipt Nat)

def Policy.used (k : Policy) (day : Nat) (j : Journal) : Nat :=
  received j day (fun r => r.under = some k.id)

def Policy.amount (k : Policy) (day : Nat) (j : Journal) (n : Nat) (f : DemandFacts) :=
  k.terms.amount day [k.due n f] j

def Policy.claim (k : Policy) (day : Nat) (j : Journal) (n : Nat) (f : DemandFacts) :=
  k.terms.claim day [k.due n f] j

def duty (k : Policy) (n : Nat) :=
  Obligations.Money.paymentDuty k.surety k.creditor (fun x => x) n

theorem formed {k : Policy} (s : k.Separate) : k.terms.check = .ok () := by
  simp [Terms.check,Policy.terms,s.1,s.2.1,s.2.2,bind,Except.bind,pure,Except.pure]

theorem limit_eq (k : Policy) (day : Nat) (j : Journal) :
    k.terms.remainingLimit day j = some (k.limit - k.used day j) := rfl



open Lean
local macro "expandCharge" : tactic => do
  let root := Name.num `_private.Obligations.Surety 0
  let av := mkIdent (root ++ `Obligations.Surety.Terms.availableTotal)
  let dis := mkIdent (root ++ `Obligations.Surety.disputedAmount)
  let lim := mkIdent (root ++ `Obligations.Surety.bounded)
  `(tactic| simp only [$av:ident,$dis:ident,$lim:ident])

theorem policyAmount {k : Policy} (s : k.Separate) {day : Nat} (starts : k.issued ≤ day)
    (j : Journal) (n : Nat) (f : DemandFacts) :
    k.amount day j n f =
      .ok (min (k.limit - k.used day j) (k.route.available f n)) := by
  have valid := formed s
  have sel : k.terms.selects (k.due n f).id (k.due n f).debtor (k.due n f).creditor = true := by
    simp [Terms.selects, Policy.terms,Policy.due]
  have after : ¬ day < k.terms.effectiveFrom := Nat.not_lt.mpr starts
  have active : k.terms.activeOn day = true := rfl
  unfold Policy.amount Terms.amount
  rw [limit_eq]
  expandCharge
  simp [valid,after,active,bind,Except.bind,pure,Except.pure,Except.map,
    forIn,List.forIn,List.forIn.loop,sel,Debt.covered,Pleas.barsSuit,Pleas.recoverable]
  expandCharge
  by_cases h : k.limit - k.used day j = 0 <;> cases g : k.route.ready f <;>
    simp [Option.filter,Policy.terms,Policy.due,Route.available,g,h,Option.elim]
  omega

theorem policyClaim {k : Policy} (s : k.Separate) {day : Nat} (starts : k.issued ≤ day)
    (j : Journal) (n : Nat) (f : DemandFacts) :
    k.claim day j n f =
      .ok (duty k (min (k.limit - k.used day j) (k.route.available f n))) := by
  unfold Policy.claim Terms.claim
  rw [show k.terms.amount day [k.due n f] j = _ from policyAmount s starts j n f]
  rfl

theorem duty_direction (k : Policy) {n : Nat} (pos : 0 < n) :
    duty k n = some ⟨k.surety,k.creditor,.perform n⟩ := by
  simp [duty,Obligations.Money.paymentDuty,Nat.ne_of_gt pos]

theorem used_step (k : Policy) (day : Nat) (j : Journal) (r : Receipt Nat) :
    k.used day (j ++ [r]) = k.used day j +
        (if r.day ≤ day ∧ r.under = some k.id then r.amount else 0) := by
  simp [Policy.used,received,List.foldl_append]
  split <;> rfl

theorem coverFormula (k : Policy) (day : Nat) (j : Journal) (r : Nat) :
    (k.terms.remainingLimit day j).map (min r) =
      some (Life.Surety.capacity k.limit (k.used day j) r) := by
  rw [limit_eq]
  simp [Life.Surety.capacity,Nat.min_comm]

theorem unspentGross (r l u : Nat) :
    min r l = Life.Surety.capacity l u r ↔ u = 0 ∨ r ≤ l - u ∨ l = 0 := by
  unfold Life.Surety.capacity
  omega



def CanPay (r d x cap y : Nat) : Prop :=
  ∃ u, Life.VScope.allocation r d x u ∧ min (d-u) cap = y

theorem reachable {r d x : Nat} (size : d ≤ r) (paid : x ≤ r) (cap y : Nat) :
    CanPay r d x cap y ↔ min (d-x) cap ≤ y ∧ y ≤ min (min d (r-x)) cap := by
  constructor
  · rintro ⟨u,h,rfl⟩
    exact (Life.Model.allocationBounds size paid cap).1 u h
  · rintro ⟨lo,hi⟩
    by_cases eq : y = cap
    · exact ⟨x-(r-d),by unfold Life.VScope.allocation; omega,by omega⟩
    exact ⟨d-y,by unfold Life.VScope.allocation; omega,by omega⟩

theorem uniqueAmount {r d x : Nat} (size : d ≤ r) (paid : x ≤ r) (cap : Nat) :
    (∃ m, ∀ y, CanPay r d x cap y ↔ y = m) ↔
      (cap ≤ d-x ∨ d = 0 ∨ d = r ∨ x = 0 ∨ x = r) := by
  simp only [reachable size paid]
  constructor
  · rintro ⟨m,h⟩
    have low := (h (min (d-x) cap)).mp (by omega)
    have high := (h (min (min d (r-x)) cap)).mp (by omega)
    omega
  · intro h
    exact ⟨min (d-x) cap, fun _ => by omega⟩

theorem unchangedWhole {r d x : Nat} (size : d ≤ r) (paid : x ≤ r) (cap : Nat) :
    (∀ y, CanPay r d x cap y ↔ y = cap) ↔ cap ≤ d-x := by
  simp only [reachable size paid]
  constructor
  · intro h
    have low := (h (min (d-x) cap)).mp (by omega)
    omega
  · intro h y
    omega

theorem cappedPart {k : Policy} (s : k.Separate) {day : Nat} (starts : k.issued ≤ day)
    (j : Journal) (f : DemandFacts) (ready : k.route.ready f = true)
    (clean : f.directlyRecoverable = 0) {r d x u : Nat}
    (size : d ≤ r) (paid : x ≤ r) (alloc : Life.VScope.allocation r d x u) :
    k.amount day j (d-u) f = (k.amount day j (r-x) f).map (min (d-u)) ∧
    k.claim day j (d-u) f =
      .ok (duty k (min (d-u) (min (k.limit - k.used day j) (r-x)))) := by
  have le := (Life.VScope.interval size paid).1 u alloc
  rw [policyAmount s starts, policyAmount s starts, policyClaim s starts]
  simp [Route.available, ready, clean, Except.map]
  constructor
  · omega
  · exact congrArg (duty k) (by omega)

open Life.Model
theorem certain_iff {v : Estimate} {lo hi : Nat}
    (l : v.low = some lo) (h : v.high = some hi) (m : Nat) :
    v.certain = some m ↔ lo = m ∧ hi = m := by
  by_cases e : lo = hi <;> simp [Estimate.certain,l,h,e] <;> omega

theorem verdict_iff {v : Estimate} {lo hi : Nat}
    (l : v.low = some lo) (h : v.high = some hi) (ord : lo ≤ hi) (n : Nat) :
    (v.within n = some true ↔ n ≤ lo) ∧
    (v.within n = some false ↔ hi < n) ∧
    (v.within n = none ↔ lo < n ∧ n ≤ hi) := by
  by_cases a : n ≤ lo
  · simp [Estimate.within,fitsAmount,l,h,a,Nat.le_trans a ord] <;> omega
  by_cases b : n ≤ hi <;> simp [Estimate.within,fitsAmount,l,h,a,b] <;> omega

theorem precise {v : Estimate} {r d x cap : Nat} (size : d ≤ r) (paid : x ≤ r)
    (l : v.low = some (min (d-x) cap)) (h : v.high = some (min (min d (r-x)) cap))
    (n m : Nat) :
    (v.certain = some m ↔ ∀ y, CanPay r d x cap y ↔ y = m) ∧
    (v.within n = some true ↔ ∀ y, CanPay r d x cap y → n ≤ y) ∧
    (v.within n = some false ↔ ∀ y, CanPay r d x cap y → y < n) ∧
    (v.within n = none ↔ ∃ a b, CanPay r d x cap a ∧ CanPay r d x cap b ∧ a < n ∧ n ≤ b) := by
  have ver := verdict_iff l h (by omega) n
  rw [certain_iff l h,ver.1,ver.2.1,ver.2.2]
  simp only [reachable size paid]
  let low := min (d-x) cap
  let high := min (min d (r-x)) cap
  refine ⟨⟨fun _ _ => by omega, ?_⟩,⟨fun _ _ _ => by omega, ?_⟩,
    ⟨fun _ _ _ => by omega, ?_⟩,⟨fun _ => ⟨low,high,by omega⟩,?_⟩⟩
  · intro e
    exact ⟨(e low).mp (by omega),(e high).mp (by omega)⟩
  · intro e; exact e low (by omega)
  · intro e; exact e high (by omega)
  · rintro ⟨a,b,ha,hb,ha',hb'⟩; omega

end Compare.C
