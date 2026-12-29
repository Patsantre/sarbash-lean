import Dogma.BankLeavesForce


set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Guarantee.BankLeaves
open Certificate (Paper)
open Obligations.IndependentGuarantee.Commencement

def fromPaper (p : Reliance.Delivery) : Act :=
  ⟨p.sent.text.issued,p.sent.step,[],[Reliance.copy p],p.signed,.yes,.yes⟩

theorem prior_iff (p : Reliance.Delivery) (t : Moment) (d : Paper) :
    (fromPaper p).left .parties t=some d ↔ Reliance.sealed p t=some d := by
  rw [Act.left_iff,Reliance.issued]
  have sender : (Reliance.copy p).text.guarantor=some p.sent.text.parties.guarantor := by
    simp only [Reliance.copy,Intake.original]
  have via : (fromPaper p).directed .parties (Reliance.copy p) ↔
      p.sent.step.recipient=p.sent.text.parties.named ∨
      p.sent.step.recipient=p.sent.text.parties.principal := by
    simp [Act.directed,fromPaper,Act.persons,Reliance.copy,Intake.original,eq_comm]
  constructor
  · rintro ⟨⟨m,_⟩,a,b,_,c,l⟩
    have eq : d=Reliance.copy p := by simpa [fromPaper] using m
    subst d
    obtain ⟨_,ok,doc,_,_,v,f,g,h⟩ := a
    have j : p.sent.step.sender=p.sent.text.parties.guarantor :=
      Option.some.inj (b.2.2.2.1.symm.trans sender)
    refine ⟨rfl,⟨ok,doc.symm,j,via.mp v,f,g,h⟩,?_,c,l⟩
    rw [←j]
    exact b
  · rintro ⟨rfl,⟨ok,doc,j,v,f,g,h⟩,b,c,l⟩
    have ne : p.sent.step.sender≠p.sent.step.recipient := by
      obtain ⟨_,_,_,_,_,_,_,pr,be,_⟩ := c
      rw [j]
      rcases v with m|m
      · rw [m]
        exact fun a => be (congrArg some a)
      · rw [m]
        exact fun a => pr (congrArg some a)
    refine ⟨⟨.head _,fun a h => by simpa [fromPaper] using h⟩,
      ⟨rfl,ok,doc.symm,rfl,ne,via.mpr v,f,g,h⟩,?_,Or.inl rfl,c,l⟩
    change Certificate.Verified _ p.sent.step.sender _ _
    rw [j]
    exact b

namespace Act



theorem qualifies {x : Act} {s t d} (h : x.left s t=some d)
    {g p b} (gg : d.text.guarantor=some g) (pp : d.text.principal=some p)
    (bb : d.text.beneficiary=some b) :
    x.step.sender=g ∧ x.step.recipient≠g ∧
    (x.step.recipient=b ∨ x.step.recipient=p ∨ x.step.recipient ∈ x.persons s) ∧
    (x.step.action=.dispatched ∨ x.step.action=.handedOver) := by
  obtain ⟨_,⟨_,_,_,_,other,r,m,_⟩,k,_⟩ := (left_iff ..).mp h
  have e := Option.some.inj (k.2.2.2.1.symm.trans gg)
  refine ⟨e,e ▸ Ne.symm other,?_,m⟩
  simp only [directed,bb,pp,Option.some.injEq] at r
  exact r.imp Eq.symm (fun a => a.imp Eq.symm id)

end Act
end Dogma.Guarantee.BankLeaves
