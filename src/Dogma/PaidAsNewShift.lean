import Dogma.PaidAsNewTests
set_option autoImplicit false
namespace Dogma.Assumption.Takeover.PaidAsNew




theorem shift (x t f g v w a b r q y z k l)
    (p : review x t f v=some (a,r,.claim y))
    (h : review x t g w=some (b,q,.claim z))
    (i : f.own=some k) (j : g.own=some l) :
    a=b ∧ r=q ∧ k+y=l+z ∧ (k<l ↔ z<y) ∧ (k=l ↔ y=z) := by
  obtain ⟨_,_,_,_,c,_,s,_,d⟩ := compare _ _ _ _ _ _ _ p
  obtain ⟨_,_,_,_,e,_,u,_,o⟩ := compare _ _ _ _ _ _ _ h
  have ab := ((charged_iff ..).mp p).2.2.2.2.1.trans
    ((charged_iff ..).mp h).2.2.2.2.1.symm
  have k1 := Option.some.inj (c.symm.trans i)
  have k2 := Option.some.inj (e.symm.trans j)
  exact ⟨ab,by omega⟩

namespace Tests
set_option maxRecDepth 19000
set_option maxHeartbeats 7200000
def fortyTwo := payment .subsidiary 42
theorem residual :
    ask fortyTwo (some 0)=some (.subsidiary,1,.claim 41) ∧
    ask fortyTwo (some 39)=some (.subsidiary,1,.claim 2) ∧
    ask fortyTwo (some 39) .full=some (.subsidiary,1,.short) ∧
    ask fortyTwo (some 41)=some (.subsidiary,1,.own) ∧
    ask fortyTwo none=some (.subsidiary,1,.openAllocation) ∧
    ask (payment .subsidiary 41) (some 39) .full=some (.subsidiary,0,.claim 2) := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Assumption.Takeover.PaidAsNew
