import Dogma.DefenceExcess
set_option autoImplicit false
namespace Dogma.Personal.Alert.AfterPayment.Fraction.Over
open Arrangement Arrangement.Source Portion

theorem accounts {c a h x w v r d p cut u}
    (ok : read c a h x w v r d p cut = some u) :
    u.title.units = OriginalReceipt.booked c a ∧
    u.cash.credited + u.cash.extra = paid p r u.title ∧
    u.cash.credited + u.demand.credited + u.demand.openAmount = u.title.units ∧
    u.demand.credited + u.demand.extra = r.what.units ∧
    u.demand.credited = min r.what.units (u.title.units-paid p r u.title) ∧
    u.demand.extra = r.what.units-(u.title.units-paid p r u.title) ∧
    (u.plea = none ↔ u.title.units ≤ paid p r u.title) := by
  obtain ⟨g,q,e,z,_,k⟩ := (answer_iff ..).mp ok
  obtain ⟨amt,pos⟩ := amount g
  have r1 := (Dogma.balance_iff ..).mpr q
  have r2 := (Dogma.settle_iff ..).mpr e
  rw [← k,← r2,← r1]
  simp only [balance,paid,settle]
  split <;> simp <;> omega

theorem available {c a h x w v r d p cut u}
    (ok : read c a h x w v r d p cut = some u) (z) :
    u.plea = some z ↔ 0 < u.demand.credited ∧ Meaning c h w v r d cut z := by
  rw [read,Option.map_eq_some'] at ok
  obtain ⟨⟨b,k⟩,m,rfl⟩ := ok
  have loss := ((inspect_iff ..).mp m).2
  simp only [fill,←resolve_iff loss z]
  split <;> rename_i cond <;> simp [cond]

theorem silent {c a h x w v r d p cut u}
    (ok : read c a h x w v r d p cut = some u) (no : Omission.Absent h.raw) :
    u.plea = some .mayRaise ↔
      0 < u.demand.credited ∧ InForce h d r.time ∧ Within h d cut := by
  rw [available ok,Meaning]
  refine ⟨fun ⟨a,b,g,_⟩ => ⟨a,b,g⟩,?_⟩
  rintro ⟨i,j,l⟩
  refine ⟨i,j,l,?_⟩
  rintro ⟨_,e,_⟩
  obtain ⟨_,_,_,_,title,_⟩ := ((answer_iff ..).mp ok).1
  have t := (trigger_iff title.1 w).mpr e
  rw [← Surplus.service,Omission.silent _ no w] at t
  contradiction

def previous (u : Fraction.Answer) : Answer :=
  ⟨u.title,⟨u.returned,u.unpaid,0⟩,⟨u.requested,u.unpaid-u.requested,0⟩,some u.plea⟩

theorem unchanged {c a h x w v r d p cut u}
    (ok : decidePart c a h x w v r d p cut = some u) :
    read c a h x w v r d p cut = some (previous u) := by
  obtain ⟨g,m,n,z,t⟩ := (Fraction.result ..).mp ok
  obtain ⟨pos,le,_⟩ := scope_of_answer ok
  apply (answer_iff ..).mpr
  refine ⟨((admitted_iff ..).mp g).1,⟨_,n,?_⟩,?_,u.plea,m,?_⟩
  · simp [previous,Balances];omega
  · simp [previous,Balances];omega
  · simp [previous,pos]

theorem oldBoundary {c a h x w v r d p cut u}
    (ok : read c a h x w v r d p cut = some u) :
    (∃ y, decidePart c a h x w v r d p cut = some y) ↔ u.demand.extra = 0 := by
  constructor
  · rintro ⟨y,g⟩
    cases Option.some.inj (ok.symm.trans (unchanged g))
    rfl
  intro k
  obtain ⟨g,⟨n,pay,s⟩,b,z,m,_⟩ := (answer_iff ..).mp ok
  have j : paid p r u.title = n := (received_iff ..).mpr pay
  have l := (amount g).2
  unfold Balances at b s
  have small : paid p r u.title + r.what.units ≤ u.title.units := by omega
  exact ⟨⟨u.title,n,u.cash.openAmount,r.what.units,z⟩,(Fraction.result ..).mpr
    ⟨(admitted_iff ..).mpr ⟨g,small⟩,m,pay,by dsimp;omega,rfl⟩⟩

end Dogma.Personal.Alert.AfterPayment.Fraction.Over
