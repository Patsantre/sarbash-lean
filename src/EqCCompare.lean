import EqCLimit
set_option autoImplicit false
namespace Compare.C
open Life Life.Model
open Obligations.Surety (DemandFacts)

def Available (k : Policy) (day : Nat) (j : Journal) (principal : Nat) (f : DemandFacts)
    (v : Estimate) : Prop :=
  ∃ n, k.amount day j principal f = .ok n ∧ k.claim day j principal f = .ok (duty k n) ∧
    v.low = some n ∧ v.high = some n ∧ v.certain = some n ∧
    ∀ q, v.within q = some (decide (q ≤ n))

theorem fixed {k : Policy} {day : Nat} {j : Journal} {principal : Nat} {f : DemandFacts}
    {v : Estimate} (s : k.Separate) (start : k.issued ≤ day)
    (lo : v.low = some (min (k.limit-k.used day j) (k.route.available f principal)))
    (hi : v.high = v.low) : Available k day j principal f v := by
  refine ⟨_,policyAmount s start j principal f,policyClaim s start j principal f,lo,
    hi.trans lo,?_,?_⟩
  · simp [Estimate.certain,hi,lo]
  · intro q; simp [Estimate.within,hi,lo,fitsAmount]


def Portions (k : Policy) (day : Nat) (j : Journal) (f : DemandFacts)
    (v : Estimate) (r d x : Nat) : Prop :=
  ∃ m, k.amount day j (r-x) f = .ok m ∧ k.claim day j (r-x) f = .ok (duty k m) ∧
   v.low = some (min (d-x) m) ∧ v.high = some (min (min d (r-x)) m) ∧
   (v.certain = some m ↔ m ≤ d-x) ∧
   (∀ y, CanPay r d x m y ↔ ∃ u, VScope.allocation r d x u ∧
     k.amount day j (d-u) f = .ok y ∧ k.claim day j (d-u) f = .ok (duty k y)) ∧
   (∀ q, (v.within q = some true ↔ ∀ y, CanPay r d x m y → q ≤ y) ∧
     (v.within q = some false ↔ ∀ y, CanPay r d x m y → y < q) ∧
     (v.within q = none ↔ ∃ y z, CanPay r d x m y ∧ CanPay r d x m z ∧ y < q ∧ q ≤ z))

theorem compareParts {k : Policy} {day : Nat} {j : Journal} {f : DemandFacts}
    {v : Estimate} {r d x : Nat} (s : k.Separate) (start : k.issued ≤ day)
    (size : d ≤ r) (paid : x ≤ r) (ready : k.route.ready f = true)
    (clean : f.directlyRecoverable = 0)
    (lo : v.low = some (min (d-x) (min (k.limit-k.used day j) (r-x))))
    (hi : v.high = some (min (min d (r-x)) (min (k.limit-k.used day j) (r-x)))) :
    Portions k day j f v r d x := by
  have av : k.route.available f (r-x) = r-x := by simp [Obligations.Surety.Route.available,ready,clean]
  have m := policyAmount s start j (r-x) f
  have c := policyClaim s start j (r-x) f
  rw [av] at m c
  refine ⟨_,m,c,lo,hi, (precise size paid lo hi 0 _).1.trans (unchangedWhole size paid _),?_,
    fun q => (precise size paid lo hi q 0).2⟩
  intro y
  constructor
  · rintro ⟨u,a,rfl⟩
    obtain ⟨eq,cl⟩ := cappedPart s start j f ready clean size paid a
    exact ⟨u,a,by rw [eq,m]; rfl,cl⟩
  · rintro ⟨u,a,amount,_⟩
    rw [(cappedPart s start j f ready clean size paid a).1,m] at amount
    exact ⟨u,a,Except.ok.inj amount⟩
end Compare.C
