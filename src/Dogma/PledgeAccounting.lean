import Dogma.PledgeRelief
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Damage

def Aligned (i : Input) (v : Test) (y : ResultLine) :=
  ∀ z, titleOf i.file=some z →
    Ahead v z i.facts.old y.before ∧ Ahead v z i.facts.now y.after

theorem previous (w l i v y) (h : y ∈ compare w l i v)
    (aligned : Aligned i v y)
    (whole : i.old.maximum=i.file.payment.primary.b.units)
    (last : i.now.maximum=i.old.maximum ∨ i.facts.event=.ended) :
    y.reduction=Lost.relief l i.facts i.file.payment.paid.attributed := by
  obtain ⟨⟨z,⟨_,_,loss⟩,t,_,_,_,c,f,d,u,_⟩,_,e,a,_⟩ := (compare_iff ..).mp h
  obtain ⟨p,q⟩ := aligned _ t
  obtain ⟨m,k,_⟩ := Inheritance.bounds _ _ t
  have x := (estimate _ _ _ _ _ p c f).2 (whole.trans k.symm)
  have b : y.after.toNew = i.facts.now.recoverable z.successor.units := by
    rcases last with l|l
    · exact (estimate _ _ _ _ _ q d u).2 (l.trans (whole.trans k.symm))
    · have empty := loss.2.2
      rw [l] at empty
      have zero : i.facts.now.netSaleProceeds=0 := empty.2
      have sums := u.2.2.1
      simp only [Obligations.Surety.Collateral.recoverable,zero];omega
  rw [m] at x b
  rw [a,e,x,b]
  rfl

theorem actualLoss (w l i y)
    (h : y ∈ compare w l i .allClaims)
    (aligned : Aligned i .allClaims y)
    (gone : i.facts.event=.ended) (pos : 0<y.reduction) :
    ∃ z, titleOf i.file=some z ∧ y.before.interest.old=z.held ∧
      y.reduction=possibleCash z i.old i.facts.old.netSaleProceeds ∧
      y.after.toNew=0 ∧
      y.reduction≤Lost.relief l i.facts i.file.payment.paid.attributed := by
  obtain ⟨⟨z,⟨_,_,loss⟩,t,_,_,_,c,f,_,u,_⟩,_,e,a,_⟩ := (compare_iff ..).mp h
  have empty := loss.2.2
  rw [gone] at empty
  have zero : i.facts.now.netSaleProceeds=0 := empty.2
  have sums := u.2.2.1
  have after : y.after.toNew=0 := by omega
  have p := (aligned _ t).1
  have lim := (estimate _ _ _ _ _ p c f).1
  rw [(Inheritance.bounds _ _ t).1] at lim
  rw [e,after,Nat.sub_zero] at a
  have ok : Lost.right l i.facts=true := by split at a <;> first | assumption | omega
  rw [if_pos ok] at a
  have val := (fixed _ _ _ _ c f).2
  split at val
  · rename_i q
    refine ⟨z,t,q,a.trans val,after,?_⟩
    simp only [Lost.relief,ok,if_true,Obligations.Surety.Collateral.recoverable,zero] at *
    omega
  · omega

theorem precludes (w l i v) (h : prevents i.file i.facts.starts i.offer=true) :
    compare w l i v=[] := by
  have k : ¬fits w i := fun e => by
    have x := ((ordinary ..).mp e.1).1
    rw [h] at x;cases x
  unfold compare pairs
  cases titleOf i.file <;> simp [k]

end Dogma.Personal.Transfer.Collateral.Damage
