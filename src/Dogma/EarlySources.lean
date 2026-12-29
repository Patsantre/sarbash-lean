import Dogma.Early


set_option autoImplicit false
namespace Dogma.Early.Sources
open DemandTime

def sources (x : Setting) (b : Bool) :=
  (x.rules.filter fun r => r.debt == x.claim.key && r.allow == b).map Rule.source

theorem explains (x b u) :
    u ∈ sources x b ↔ ∃ r ∈ x.rules, r.debt=x.claim.key ∧ r.allow=b ∧ r.source=u := by
  simp [sources,List.mem_map,List.mem_filter,and_assoc]

theorem nonempty (x b) : (∃ u, u ∈ sources x b) ↔ Grounded true x b := by
  simp only [explains,Grounded]
  exact ⟨fun ⟨_,r,m,h,g,_⟩ => ⟨r,m,h,g,Or.inl trivial⟩,
    fun ⟨r,m,h,g,_⟩ => ⟨_,r,m,h,g,rfl⟩⟩

theorem permission (s x) (h : Trade s x) :
    right s .illustration x = .yes ↔
      (¬∃ u, u ∈ sources x false) ∧ ∃ u, u ∈ sources x true := by
  rw [special_iff s x h,nonempty,nonempty]

theorem prohibition (s x) (h : Trade s x) :
    right s .illustration x = .no ↔ ¬∃ u, u ∈ sources x true := by
  simp [right,(business_iff ..).mpr h,(decision_iff ..).2.2,Permit,nonempty]

theorem anySource (u : Source) :
    right .both .illustration {cargo with rules:=[⟨7,u,true⟩]}=.yes ∧
    right .both .illustration {cargo with rules:=[⟨8,u,true⟩]}=.no := by
  cases u <;> decide

def mixed := {cargo with rules:=[⟨7,.habit,true⟩,⟨8,.terms,true⟩,⟨7,.nature,true⟩,⟨7,.law,false⟩]}
theorem references :
    sources mixed true=[.habit,.nature] ∧ sources mixed false=[.law] ∧
    right .both .illustration mixed=.clash ∧
    right .both .illustration {cargo with creditorBusiness:=false}=.yes ∧
    right .either .illustration {cargo with creditorBusiness:=false}=.no := by decide
end Dogma.Early.Sources
