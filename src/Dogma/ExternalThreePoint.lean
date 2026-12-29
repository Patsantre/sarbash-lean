import Dogma.ExternalThreeTests
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
namespace Dogma.Guarantee.ExternalThree.Tests
def testAt (p : Nat) (t := 4) :=
  asking (withPayment {last p with time:=⟨16,t⟩}) smaller

theorem amount :
    run (testAt 34) changed=[⟨some (due 26),[],false,false,.pay (due 1)⟩] ∧
    run (testAt 35) changed=[⟨some (due 25),[],false,false,.satisfied⟩] ∧
    run (testAt 36) changed=[] ∧
    run (testAt 36 5) changed=[⟨some (due 60),[],false,false,.pay (due 35)⟩] ∧
    run (testAt 34) normal=run (testAt 34) changed ∧
    run (testAt 34) changed [19]=[unmet 26] := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.ExternalThree.Tests
namespace Dogma.Guarantee.ExternalThree



theorem sameDebt {i u v x y p q} (a : p ∈ (report i u x).2) (b : q ∈ (report i v y).2) :
    p.debt=q.debt := by
  have h := (stock_iff ..).mpr (((evaluate_iff ..).mp a).2.1)
  have k := (stock_iff ..).mpr (((evaluate_iff ..).mp b).2.1)
  exact Option.some.inj (h.symm.trans k)

theorem canDiffer :
    ∃ i u v x p q, p ∈ (report i u x).2 ∧ q ∈ (report i v x).2 ∧
      p.debt=some (Tests.due 60) ∧ q.debt=p.debt ∧
      p.action=.pay (Tests.due 60) ∧ q.action=.unmet := by
  open Tests in
    exact ⟨base,terms,signed base [42,19],Tests.changed,owed 60,unmet 60,.head _,.head _,rfl,rfl,rfl,rfl⟩
end Dogma.Guarantee.ExternalThree
