import Dogma.DefenceTogetherAnswer
set_option autoImplicit false
namespace Dogma.Personal.Alert.AfterPayment.Fraction.Parallel
open Arrangement Arrangement.Source Portion
open Transfer.SuretyOutcome (Cover Joint)

theorem amounts {c a h x w v r d p cut es u}
    (ok : (es,u) ∈ read c a h x w v r d p cut) :
    u.title.units = OriginalReceipt.booked c a ∧
    u.cash.credited + u.cash.extra = volume u.title r.time es ∧
    u.cash.credited + u.demand.credited + u.demand.openAmount = u.title.units ∧
    u.demand.credited + u.demand.extra = r.what.units ∧
    u.demand.credited = min r.what.units (u.title.units-volume u.title r.time es) ∧
    min r.what.units (u.title.units-paid p r u.title) ≤ u.demand.credited ∧
    (u.plea = none ↔ u.title.units ≤ volume u.title r.time es) := by
  obtain ⟨g,_,k,q,e,z,_,t⟩ := (answer_iff ..).mp ok
  obtain ⟨amt,pos⟩ := Over.amount g
  have l := lower k u.title
  have r1 := (Dogma.balance_iff ..).mpr q
  have r2 := (Dogma.settle_iff ..).mpr e
  rw [← t,← r2,← r1]
  simp only [balance,paid,settle]
  split <;> simp <;> omega



theorem minimum {c a h x w v r d p cut es u}
    (ok : (es,u) ∈ read c a h x w v r d p cut) :
    ∃ y, (seen p r,y) ∈ read c a h x w v r d p cut ∧ y.title = u.title ∧
      y.demand.credited = min r.what.units (u.title.units-paid p r u.title) ∧
      ∀ ts z, (ts,z) ∈ read c a h x w v r d p cut → y.demand.credited ≤ z.demand.credited := by
  obtain ⟨b,k,i,g,_,rfl⟩ := (entry ..).mp ok
  let y := make (seen p r) r b (resolve h d r.time cut k)
  have s : (seen p r,y) ∈ read c a h x w v r d p cut :=
    (entry ..).mpr ⟨b,k,i,g,allPaid ..,rfl⟩
  have hm := (amounts s).2.2.2.2.1
  refine ⟨y,s,rfl,hm,?_⟩
  intro ts z pz
  have l := (amounts pz).2.2.2.2.2.1
  obtain ⟨b',k',m,_,_,rfl⟩ := (entry ..).mp pz
  rw [i] at m
  cases m
  rw [hm]
  exact l

theorem defence {c a h x w v r d p cut es u}
    (ok : (es,u) ∈ read c a h x w v r d p cut)
    (no : Omission.Absent h.raw) (alive : InForce h d r.time) (scope : Within h d cut)
    (left : paid p r u.title < u.title.units) :
    u.plea = some .mayRaise ∧
    0 < min r.what.units (u.title.units-paid p r u.title) ∧
    min r.what.units (u.title.units-paid p r u.title) ≤ u.demand.credited := by
  have pos := (Over.amount ((answer_iff ..).mp ok).1).2
  have b := (amounts ok).2.2.2.2.2.1
  exact ⟨(silent ok no).mpr ⟨by omega,alive,scope⟩,by omega,b⟩

theorem unchanged {c a h x w v r d p cut u}
    (ok : Over.read c a h x w v r d p cut = some u) :
    (seen p r,u) ∈ read c a h x w v r d p cut ∧
    ∀ es y, (es,y) ∈ read c a h x w v r d p cut → es = seen p r ∧ y = u := by
  obtain ⟨⟨reg,f,l,i,t,a1,a2,a3,a4,a5,a6,ord,m⟩,q,e,z,b,j⟩ :=
    (Over.answer_iff ..).mp ok
  have s : (seen p r,u) ∈ read c a h x w v r d p cut := by
    apply (answer_iff ..).mpr
    refine ⟨⟨reg,f,l,i,t,a1,a2,a3,a4,a5,a6,.nil,?_⟩,⟨oldOrder ord,?_⟩,allPaid ..,q,e,z,b,j⟩
    · simp [seen]
    intro y p
    obtain ⟨d,a,_,v⟩ := m y p
    exact ⟨d,a,v⟩
  refine ⟨s,?_⟩
  intro es y v
  obtain ⟨_,_,_,_,k,_⟩ := (entry ..).mp v
  have tie : ∀ e ∈ seen p r, e.time ≠ r.time := by
    intro e h g
    have l := (m e h).2.2.1
    rw [g] at l
    simp [Moment.earlier] at l
  have eq := noTie k tie
  subst es
  obtain ⟨_,_,f,_,_,rfl⟩ := (entry ..).mp s
  obtain ⟨_,_,g,_,_,rfl⟩ := (entry ..).mp v
  rw [f] at g
  cases g
  exact ⟨rfl,rfl⟩

end Dogma.Personal.Alert.AfterPayment.Fraction.Parallel
