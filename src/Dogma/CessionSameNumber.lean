import Dogma.CessionPolicyTests
set_option autoImplicit false
namespace Dogma.Cession.Policy.Tests
def sameNumbers (remaining : Nat) :=
  {f with right:={original with b:={original.b with deal:=35,units:=remaining}}, duty:={coverage with source:=12}}

theorem differentGrounds (c x t n s) (h : step c x t n=some s) :
    c.right.b.basis=.injury ∧ c.duty.basis=.agreement ∧ c.duty.key≠c.right.b.key := by
  obtain ⟨_,w,r,_,_,_,_,_,_,_,d,_⟩ := (facts ..).mp ((step_iff ..).mp h).1
  exact ⟨w,r,d⟩

theorem numbering :
    amounts (sameNumbers 80)=some (30,50,50,0,⟨5,1⟩) ∧
    amounts (sameNumbers 31)=some (30,1,1,0,⟨5,1⟩) ∧
    amounts (sameNumbers 30)=none ∧
    amounts {(sameNumbers 80) with right:={original with b:={original.b with key:=87,deal:=35}}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Policy.Tests
