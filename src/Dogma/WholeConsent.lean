import Dogma.WholeAmount
set_option autoImplicit false
namespace Dogma.Whole.Package
open Obligations.ContractTransfer
open Assumption.Defence (Time)

theorem part {α : Type} (x : α) (as bs : List α) :
    x∈as++bs ↔ x∈as ∨ x∈bs := by
  induction as with
  | nil => simp
  | cons y ys ih => simp [ih,or_assoc]

theorem inventory_id (c k) (h : k∈listed c) : k.id∈inventory c := by
  simp only [listed,part,List.mem_map] at h
  rcases h with ⟨a,m,rfl⟩|⟨b,m,rfl⟩
  · simp only [inventory,part,List.mem_map]
    exact .inl (.inl ⟨a,m,rfl⟩)
  · simp only [inventory,part,List.mem_map]
    exact .inl (.inr ⟨b,m,rfl⟩)

theorem effects (c p t s h a) (yes : complete c p t s=some (h,a)) :
    ∀ k∈listed c,transferred c k.id t s=some true := by
  intro k m
  have d := ((total ..).mp yes).2.2.2.1
  exact (member ..).mpr ⟨inventory_id c k m,_,d,((each _ _ _ _ _ _ yes) k m).2⟩

theorem rejected (c : Contract) (p : Paper) (t s signed : Time)
    (d : Obligations.DebtAssumption.Decision)
    (checked : c.check t s=.ok ())
    (vote : c.agreement.decide c.facts t s=.ok d)
    (missing : d.finding=.noConsent) (sig : d.agreed=some signed)
    (whole : c.severability=none)
    (time : t.before (c.agreement.notBefore.elim signed
      (Obligations.ClaimTransfer.Future.later signed))=false) :
    complete c p t s=none := by
  cases h : complete c p t s with
  | none => rfl
  | some pair =>
    obtain ⟨z,a⟩ := pair
    obtain ⟨f,_,_,r,_,k,_⟩ := (total ..).mp h
    obtain ⟨_,_,l,u,_,_,v,_⟩ := f
    have invalid := c.withoutConsent t s signed d checked l vote missing sig u whole v time
    rw [r] at invalid
    have bad := congrArg Decision.status (Except.ok.inj invalid)
    rw [k] at bad
    contradiction

theorem incompatible (c p t s a)
    (h : review c p t s=some a) (v : a.decision.status≠.replaced) :
    complete c p t s=none := by
  simp [complete,h]
  cases a.decision.disposition <;> simp [guard,v]
end Dogma.Whole.Package
