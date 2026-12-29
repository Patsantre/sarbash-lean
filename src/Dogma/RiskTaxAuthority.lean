import Dogma.RiskTaxTests


set_option autoImplicit false
namespace Dogma.Indemnify.Increase.Tax
theorem authority (a i x) (p : relates a i x=true) :
    x.agency≠a.group.obligor.person ∧ x.agency≠a.group.claimant.person ∧
    x.agency≠x.owner ∧ Dossier.identifies a (.refusal x.agency x.owner)=.yes := by
  simp only [relates,Bool.and_eq_true,beq_iff_eq,and_assoc] at p
  obtain ⟨_,_,r,_,_,_,_,_,e,z⟩ := p
  have k := ((event ..).mp e).2.2.2.2.2.1
  have u : a.risk=.tax x.agency := k.trans r
  refine ⟨?_,?_,?_,?_⟩
  · simp [Dossier.external] at z; exact z.1.1.2
  · simp [Dossier.external] at z; exact z.1.1.1
  · simp [Dossier.external] at z; exact z.1.2
  simp [Dossier.identifies,u,z,Evidence.ofOption]

theorem adjudicator (f w x s r) (p : Ledger.consider f w x s=some r) :
    Dossier.identifies f.terms (.refusal s.proof.agency s.proof.owner)=.yes := by
  exact (authority _ _ _ (Ledger.personal _ _ _ _ _ p).2.2.2.1).2.2.2

namespace AuthorityTests
open Indemnify.Trials (window day loss)
def check (k : Person) :=
  let a := {personal with risk:=.tax k}
  let l := loss a 32 60
  let x := {refusal with agency:=k}
  let f := {Ledger.Tests.file x (some judgment) with terms:=a,matter:=Indemnify.Trials.event a}
  Ledger.consider f {window with attribution:=.direct} l ⟨link a,l,x⟩
theorem roles :
    check 1=none ∧ check 2=none ∧ check 8=some (.adjudicated 60 45) ∧
    check 9=some (.adjudicated 60 45) ∧
    test {refusal with agency:=1} {personal with risk:=.tax 1}=none ∧
    test {refusal with agency:=2} {personal with risk:=.tax 2}=none := by
  repeat' first | apply And.intro | rfl
end AuthorityTests
end Dogma.Indemnify.Increase.Tax
