import Dogma.MercyClearing



set_option autoImplicit false
namespace Dogma.Mercy.Forecast
abbrev Entries := List (Item Delivery)

structure Situation where
  terms : Clause
  money : Key
  atCut : Moment
  rights : List Interest
  received : Entries
  counterfactual : List Entries
  urgencyCost : Nat
  deriving DecidableEq, Repr

def part (a : Clause) (t : Moment) (xs : Entries) :=
  Trace.ordered xs &&
  xs.all fun e => e.uid != a.pact.id && a.pact.signed.earlier e.time &&
    e.time.through t && a.principal.direct e

def Variant (a : Clause) (t : Moment) (xs : Entries) :=
  Trace.Admissible xs ∧ ∀ e ∈ xs,e.uid≠a.pact.id ∧
    a.pact.signed.earlier e.time=true ∧ e.time.through t=true ∧ Qualifies a.principal e

theorem variant (a t xs) : part a t xs=true ↔ Variant a t xs := by
  simp [part,Variant,Trace.ordered_iff,List.all_eq_true,direct_iff,and_assoc]

def ready (f : Situation) :=
  let a := f.terms
  a.principal.object==.money f.money && a.penalty.object==.money f.money &&
  f.counterfactual != [] && f.counterfactual.all (part a f.atCut) &&
  f.received.all fun e => a.pact.signed.earlier e.time && e.time.through f.atCut &&
    (a.principal.direct e || a.penalty.direct e)

def Comparables (f : Situation) :=
  let a := f.terms
  a.principal.object=.money f.money ∧ a.penalty.object=.money f.money ∧
  f.counterfactual≠[] ∧ (∀ xs ∈ f.counterfactual,Variant a f.atCut xs) ∧
  ∀ e ∈ f.received,a.pact.signed.earlier e.time=true ∧ e.time.through f.atCut=true ∧
    (Qualifies a.principal e ∨ Qualifies a.penalty e)

theorem comparables (f) : ready f=true ↔ Comparables f := by
  simp [ready,Comparables,List.all_eq_true,direct_iff,variant,and_assoc]

def danger (f : Situation) :=
  f.counterfactual.any fun xs =>
    decide (0<(balance f.terms.principal f.atCut xs).openAmount)

def Exposed (f : Situation) :=
  ∃ xs ∈ f.counterfactual,∃ n, Received f.terms.principal f.atCut xs n ∧
    n<f.terms.principal.units

theorem possible (f) : danger f=true ↔ Exposed f := by
  have l (b t xs) : 0<(balance b t xs).openAmount ↔
      ∃ n, Received b t xs n ∧ n<b.units := by
    simp [balance,settle,←received_iff]
    omega
  simp only [danger,Exposed,List.any_eq_true,decide_eq_true_eq,l]

def service (f : Situation) :=
  let a := f.terms
  reported .contract a a.penalty a.principal f.atCut f.rights f.received

def Fulfilled (f : Situation) (t : Moment) (n : Nat) :=
  let a := f.terms
  a.due.earlier a.pact.signed=true ∧ a.pact.signed.earlier a.last=true ∧
  AtPayment .contract a.pact a.penalty a.principal a.last f.atCut f.rights f.received t n

theorem service_iff (f t n) : service f=some (t,n) ↔ Fulfilled f t n := by
  simp only [service,Fulfilled,reported_iff,true_and]

theorem closed {f t n} (p : service f=some (t,n)) :
    (balance f.terms.principal f.atCut f.received).openAmount=0 := by
  obtain ⟨_,_,_,z,_,_,g,_,_⟩ := (service_iff ..).mp p
  obtain ⟨_,_,_,u,_,q,w,l⟩ := g
  rw [←received_iff] at w
  have k := cut_monotone f.terms.principal (subsequent f.terms.pact f.received) _ _ u
  have m (xs : Entries) :
      volume f.terms.principal f.atCut (subsequent f.terms.pact xs) ≤
        volume f.terms.principal f.atCut xs := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      unfold subsequent at *
      simp only [List.filter]
      split <;> simp only [volume] <;> split <;> omega
  have j := m f.received
  simp only [balance,settle]
  omega
end Dogma.Mercy.Forecast
