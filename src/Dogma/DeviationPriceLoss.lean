import Dogma.DeviationPriceLedger




set_option autoImplicit false
namespace Dogma.Exchange.DeviationPrice
open DeviationBasis Redress.ExchangeFile

def fullStay (h : Story) (e : Item Exit) : Stay := some ⟨e,h.order.cash.units⟩



def lossCase (d : File) (h : Story) (e : Item Exit) (x : Harm) (n : Nat) :=
  run d h.point fun v =>
    let u := holdNotice e x
    ((report d h (.respond u) v).outcome,
      (debt h u).bind fun _ => hearing d h v (duty (original h) x) (fullStay h e) n)



theorem lossCase_iff (d h e x n v st r link a) :
    (v,Result.response st (some r) link,a) ∈ lossCase d h e x n ↔
    (h.point,v) ∈ d.versions ∧ reaction d h v (holdNotice e x) = st ∧
    Owed h (holdNotice e x) r ∧ reference d h v (holdNotice e x) = link ∧
    hearing d h v (duty (original h) x) (fullStay h e) n = a := by
  simp only [lossCase, run_iff, report, Prod.mk.injEq, Result.response.injEq, ← debt_iff]
  cases debt h (holdNotice e x) <;> simp [and_assoc]



theorem citedLoss_iff (d h e x n v r) :
    (v,Result.response (some .reserved) (some r) (some true),some Batch.Answer.pass) ∈
      lossCase d h e x n ↔
    (h.point,v) ∈ d.versions ∧ Owed h (holdNotice e x) r ∧
    Cites d h v (holdNotice e x) ∧ Right d h v (duty (original h) x) (fullStay h e) n := by
  rw [lossCase_iff, hearing_iff]
  constructor
  · rintro ⟨i,_,o,l,a⟩
    have ref := (reference_iff ..).mp ⟨(debt_iff ..).mpr o,l⟩
    exact ⟨i,o,((cited_iff ..).mp ref).2,a⟩
  · rintro ⟨i,o,c,a⟩
    have l := ((reference_iff ..).mpr ((cited_iff ..).mpr ⟨o,c⟩)).2
    obtain ⟨g,_,z,_,_,eff,ext,_⟩ := c
    have r := (reaction_iff d h v (holdNotice e x)).mpr ⟨o.1,g,z,eff,ext⟩
    exact ⟨i,r,o,l,a⟩



theorem lossBalance (d h e x n v st r link a)
    (i : (v,Result.response st (some r) link,a) ∈ lossCase d h e x n) :
    r + volume (duty (original h) x) h.cut (paidSince (original h) x h.cut) = x.amount := by
  have o := ((lossCase_iff ..).mp i).2.2.1
  have paid := (debt_iff ..).mpr o
  rw [debt, if_pos o.1] at paid
  exact account _ _ _ _ _ _ _ paid

theorem lossBounds (d h e x n v st r link)
    (i : (v,Result.response st (some r) link,some Batch.Answer.pass) ∈ lossCase d h e x n) :
    r + (measured x h.cut).received = x.amount ∧
    0 < n ∧ volume h.order.cash h.cut h.xs + n ≤ h.order.cash.units := by
  obtain ⟨_,_,o,_,a⟩ := (lossCase_iff ..).mp i
  have receipt := ((consistent_iff ..).mp o.2.1).2.2.2.2.2.1
  simp only [holdNotice] at receipt
  have sum := lossBalance _ _ _ _ _ _ _ _ _ _ i
  rw [(received_iff ..).mpr receipt] at sum
  exact ⟨sum,priceBound _ _ _ _ _ _ ((hearing_iff ..).mp a)⟩

end Dogma.Exchange.DeviationPrice
