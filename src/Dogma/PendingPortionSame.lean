import Dogma.PendingPortionTests
set_option autoImplicit false
namespace Dogma.PendingPortion
open Optional Optional.Time Optional.Demand Optional.Filing
open Optional.Filing.Nominal.Presentation



theorem sameReceipts {u r f q y w s z}
    (a : y ∈ outcomes u r f q) (c : z ∈ outcomes w s f q) :
    y.chooser=z.chooser ∧ y.firstTaken=z.firstTaken ∧
    y.secondTaken=z.secondTaken ∧ y.balance=z.balance := by
  obtain ⟨b,p,_,j⟩ := (outcomes_iff ..).mp a
  obtain ⟨e,d,_,k⟩ := (outcomes_iff ..).mp c
  have eq : b=e := Option.some.inj (p.head.symm.trans d.head)
  subst e
  exact ⟨j.chooser.trans k.chooser.symm,
    Bool.eq_iff_iff.mpr (j.received.trans k.received.symm),
    Bool.eq_iff_iff.mpr (j.receivedNext.trans k.receivedNext.symm),
    Option.eq_of_eq_some (fun x => (j.final x).trans (k.final x).symm)⟩



theorem changeNeedsBasis {u r f q y z}
    (a : y ∈ outcomes u r f q) (c : z ∈ outcomes u r f q)
    (diff : y.secondDuty≠z.secondDuty) : y.atOffer≠z.atOffer := by
  intro eq
  obtain ⟨b,p,_,j⟩ := (outcomes_iff ..).mp a
  obtain ⟨e,d,_,k⟩ := (outcomes_iff ..).mp c
  have same : b=e := Option.some.inj (p.head.symm.trans d.head)
  subst e
  have y2 := j.second
  rw [eq] at y2
  exact diff (y2.unique k.second)
end Dogma.PendingPortion
