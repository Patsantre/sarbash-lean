import Dogma.Rescue
import Dogma.Gain



set_option autoImplicit false
namespace Dogma.Origin.FactSource

open Rescue

theorem requiresFact (r : Reading) (a : Circumstance) (g : Ground)
    (h : catalog r a = some g) : a.occurred = true :=
  ((classifies_iff r a g).mp h).1

theorem divergence (a : Circumstance) :
    catalog .explanation a ≠ catalog .quote a ↔
    a.occurred = true ∧ (a.kind = .conduct ∨ a.kind = .event) ∧
      a.reference = .otherLaw := by
  rcases a with ⟨o,k,r⟩
  cases o <;> cases k <;> cases r <;> decide

theorem onlyExtension (a : Circumstance) (g : Ground)
    (h : catalog .quote a = some g) : catalog .explanation a = some g := by
  by_cases e : catalog .explanation a = catalog .quote a
  · exact e.trans h
  obtain ⟨o,k,r⟩ := (divergence a).mp e
  rcases k with k|k <;> simp [catalog,o,k,r,other] at h



theorem careSource (d : File) (b : Bond) (r : Reading)
    (h : expenses d = some b) :
    ∃ c u, d.support = some c ∧ d.back = some u ∧ c.uid = b.source ∧
      c.deal = b.deal ∧ c.what.animal = u.animal ∧
      b.creditor = c.what.keeper ∧ b.debtor = u.toWhom ∧
      b.units = c.what.cost ∧ u.returned.through d.cutoff = true ∧
      catalog r ⟨u.returned.through d.cutoff,.conduct,.code⟩ = some b.basis := by
  obtain ⟨c,u,s,t,i,_,a,w,_,e,_,_,rfl⟩ := (costs_iff d b).mp h
  refine ⟨c,u,s,t,rfl,i,a,rfl,w.symm,rfl,e,?_⟩
  simp [catalog,e,other]

theorem promiseSource (d : File) (b : Bond) (r : Reading)
    (h : reward d = some b) :
    ∃ p f, d.announced = some p ∧ d.discovered = some f ∧ p.uid = b.source ∧
      p.deal = b.deal ∧ f.thing = p.what.thing ∧ b.creditor = f.finder ∧
      b.debtor = p.what.maker ∧ p.time.earlier f.found = true ∧
      catalog r ⟨p.time.through d.cutoff,.unilateral,.none⟩ = some b.basis := by
  obtain ⟨p,f,s,t,⟨i,_,e,_⟩,a,w,_,_,rfl⟩ := (reward_iff d b).mp h
  exact ⟨p,f,s,t,rfl,i,a,rfl,rfl,w,by simp [catalog,e]⟩

theorem wrongful (d : Item Gain.Damage) (b : Bond) (r : Reading)
    (h : Gain.indemnity d = some b) :
    d.what.wrongful = true ∧ d.what.caused = true ∧ d.uid = b.source ∧
      catalog r ⟨d.what.caused,.damage,.none⟩ = some b.basis := by
  obtain ⟨_,c,w,_,rfl⟩ := (Gain.indemnity_iff d b).mp h
  exact ⟨w,c,rfl,by simp [catalog,c]⟩

namespace Tests
def dog (t : Moment) (object owner : Nat) (will : Bool) : File :=
  {common 10 with
    cutoff := t
    back := some ⟨object,owner,⟨6,1⟩⟩
    support := some ⟨2,7,⟨3,2⟩,⟨10,2,20,⟨3,2⟩,8,will⟩⟩}

theorem reunion :
    together 10 (dog ⟨6,0⟩ 2 20 false) = (30,0) ∧
    together 10 (dog ⟨6,1⟩ 2 20 false) = (30,8) ∧
    together 10 (dog ⟨6,1⟩ 2 20 true) = (30,8) ∧
    together 10 (dog ⟨6,1⟩ 3 20 false) = (30,0) ∧
    together 10 (dog ⟨6,1⟩ 2 21 false) = (30,0) := by decide

theorem grounds :
    catalog .explanation ⟨false,.event,.otherLaw⟩ = none ∧
    catalog .explanation ⟨true,.event,.otherLaw⟩ = some .statute ∧
    catalog .quote ⟨true,.event,.otherLaw⟩ = none ∧
    catalog .quote ⟨true,.event,.code⟩ = some .statute ∧
    catalog .quote ⟨true,.agreement,.otherLaw⟩ = some .agreement ∧
    (Gain.indemnity ⟨8,7,⟨1,1⟩,⟨2,20,10,true,true,6⟩⟩).isSome = true ∧
    Gain.indemnity ⟨8,7,⟨1,1⟩,⟨2,20,10,true,false,6⟩⟩ = none := by decide
end Tests
end Dogma.Origin.FactSource
