import Dogma.DamagesConsensus


set_option autoImplicit false
namespace Dogma.Injury.Selection.Forecast

def fits (lo hi fee err : Nat) : Bool :=
  decide (lo ≤ hi ∧ fee ≤ lo+err ∧ hi ≤ fee+err)


def Accurate (lo hi fee err : Nat) : Prop :=
  lo ≤ hi ∧ ∀ damage, lo ≤ damage → damage ≤ hi →
    let z := remaining .after .exclusive fee damage none 0 0
    z.2=0 ∧ z.1 ≤ damage+err ∧ damage ≤ z.1+err

theorem unchanged (fee damage : Nat) :
    remaining .after .exclusive fee damage none 0 0=(fee,0) := by
  change (fee-0,0-0)=(fee,0)
  simp

theorem allOutcomes (lo hi fee err) : fits lo hi fee err=true ↔ Accurate lo hi fee err := by
  simp only [fits,decide_eq_true_eq,Accurate,unchanged]
  constructor
  · rintro ⟨h,a,b⟩
    refine ⟨h,?_⟩
    intro d l u
    exact ⟨True.intro,by omega,by omega⟩
  · rintro ⟨h,p⟩
    exact ⟨h,(p lo (Nat.le_refl _) h).2.1,(p hi h (Nat.le_refl _)).2.2⟩

theorem feasible (lo hi err) :
    (∃ fee, Accurate lo hi fee err) ↔ lo ≤ hi ∧ hi-lo ≤ 2*err := by
  simp only [← allOutcomes,fits,decide_eq_true_eq]
  constructor
  · rintro ⟨a,p⟩
    omega
  · intro p
    exact ⟨(lo+hi)/2,by omega⟩

def best (lo hi : Nat) := (hi-lo+1)/2
theorem optimal (lo hi) (h : lo ≤ hi) :
    Accurate lo hi ((lo+hi)/2) (best lo hi) ∧
    ∀ a r, Accurate lo hi a r → best lo hi ≤ r := by
  constructor
  · rw [← allOutcomes]
    simp only [fits,decide_eq_true_eq,best]
    omega
  · intro a r k
    have t := (feasible lo hi r).mp ⟨a,k⟩
    unfold best
    omega

theorem exactFit (lo hi fee) : Accurate lo hi fee 0 ↔ lo=hi ∧ hi=fee := by
  simp only [← allOutcomes,fits,decide_eq_true_eq]
  omega

theorem narrowing (lo hi l h a e) (x : lo ≤ l) (y : h ≤ hi) (z : l ≤ h) :
    Accurate lo hi a e → Accurate l h a e := by
  simp only [← allOutcomes,fits,decide_eq_true_eq]
  omega

theorem onClaim (reading v t s history x src e a n)
    (h : (.exclusive,n) ∈ petition reading v t s history x src e a [])
    (lo hi err : Nat) (b : fits lo hi a.charge.units err=true)
    (l : lo ≤ a.loss.units) (u : a.loss.units ≤ hi) :
    x.what.remedy=.penalty ∧ n=a.charge.units ∧ n ≤ a.loss.units+err ∧ a.loss.units ≤ n+err := by
  obtain ⟨_,ok,z,hz,qn⟩ := (legalChoice_iff ..).mp ((exclusivePenalty ..).mp h).1
  have w : x.what.remedy=.penalty := by simpa [permits] using ok
  have val := ((allOutcomes ..).mp b).2 a.loss.units l u
  simp only [unchanged] at val
  simp only [settle,Price.on,List.mem_map,Prod.mk.injEq] at hz
  obtain ⟨_,_,_,rfl,rfl⟩ := hz
  rw [w] at qn
  have eq : a.charge.units=n := by
    change (a.charge.units-0)=n at qn
    simpa using qn
  rw [← eq]
  exact ⟨w,rfl,val.2⟩
end Dogma.Injury.Selection.Forecast
