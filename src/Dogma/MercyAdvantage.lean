import Dogma.MercyForecast


set_option autoImplicit false
namespace Dogma.Mercy.Forecast

def result (f : Situation) :=
  if ready f then
    (service f).map fun p =>
      (p.1,p.2,danger f && (balance f.terms.principal f.atCut f.received).openAmount==0,
        decide (f.urgencyCost<p.2))
  else none

def Cheaper (f : Situation) (n : Nat) :=
  f.terms.principal.units + (f.terms.penalty.units-n) + f.urgencyCost <
    f.terms.principal.units + f.terms.penalty.units

theorem bounds {f t n} (h : service f=some (t,n)) :
    n≤f.terms.penalty.units ∧
    n=min (f.terms.penalty.units-
      volume f.terms.penalty t (subsequent f.terms.pact f.received)) f.terms.pact.remission := by
  unfold service at h
  have p := (forgiven _ _ _ _ _ _ _ _ _ h).1
  exact ⟨by omega,p⟩

theorem iffBenefit {f t n} (h : service f=some (t,n)) :
    Cheaper f n ↔ f.urgencyCost<n := by
  have p := (bounds h).1
  unfold Cheaper
  omega

theorem exact (f t n safer gains) : result f=some (t,n,safer,gains) ↔
    Comparables f ∧ Fulfilled f t n ∧ (safer=true ↔ Exposed f) ∧
      (gains=true ↔ Cheaper f n) := by
  rw [←comparables,←service_iff,←possible]
  cases g : ready f
  · simp [result,g]
  cases h : service f with
  | none => simp [result,g,h]
  | some p =>
    obtain ⟨u,k⟩ := p
    simp only [result,g,h,closed h,if_true,beq_self_eq_true,Bool.and_true,
      Option.map_some,Option.some.injEq,Prod.mk.injEq,true_and]
    constructor
    · rintro ⟨rfl,rfl,rfl,rfl⟩
      simp [iffBenefit h]
    · rintro ⟨⟨rfl,rfl⟩,e,d⟩
      rw [iffBenefit h] at d
      have u : danger f=safer := by cases safer <;> cases w : danger f <;> simp_all
      have v : decide (f.urgencyCost<k)=gains := by cases gains <;> simp_all
      simp [Option.map,u,v]

theorem both {f t n} : result f=some (t,n,true,true) ↔
    Comparables f ∧ Fulfilled f t n ∧ Exposed f ∧ Cheaper f n := by
  simp [exact]

theorem uncertain (f : Situation) : result {f with counterfactual:=[]}=none := by
  simp [result,ready]



def gains (lost saved fees : Nat) := decide (lost<saved+fees)

def exchanged (p q b d t rights c e) :=
  (Mercy.both p q b d t rights).map fun z =>
    (z.1,z.2,gains (b.units-z.1) (d.units-z.2) c,gains (d.units-z.2) (b.units-z.1) e)

theorem exchange (p q b d t rights c e i j) :
    exchanged p q b d t rights c e=some (i,j,true,true) ↔
    Mercy.both p q b d t rights=some (i,j) ∧
      b.units-i<d.units-j+c ∧ d.units-j<b.units-i+e := by
  unfold exchanged
  cases Mercy.both p q b d t rights with
  | none => simp
  | some z =>
    obtain ⟨u,v⟩ := z
    simp [gains]
    constructor
    · rintro ⟨rfl,rfl,h,k⟩;exact ⟨⟨rfl,rfl⟩,h,k⟩
    · rintro ⟨⟨rfl,rfl⟩,h,k⟩;exact ⟨rfl,rfl,h,k⟩

theorem noFreeProfit (p q b d t rights i j) :
    exchanged p q b d t rights 0 0≠some (i,j,true,true) := by
  intro h
  obtain ⟨_,e,u⟩ := (exchange ..).mp h
  omega
end Dogma.Mercy.Forecast
