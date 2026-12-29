import Dogma.FineRecord
import Dogma.DamagesJoint



set_option autoImplicit false
namespace Dogma.Forfeit.Court.Bench.Record.Burden
open Law.File.Fine
open Redress (Loss)
abbrev Exhibit := Loss × Moment
def hearing (c : Claim) (f : File) (e : Exhibit) : Compensate.Case :=
  ⟨c,f.evidence,e.1,e.2⟩
def sanction (v k) (f : File) (c : Claim) (n : Nat) :=
  admissible v k f c n && c.principal.debtor != c.principal.creditor &&
    decide (0<c.principal.units)

def proven (v : Reading) (k : Minimum) (f : File) (c : Claim) (n : Nat) (d : Option Exhibit) : Option Nat := do
  let e ← d
  let p ← Compensate.judgment v k (hearing c f e) n
  return p.loss.units

def consider (v k f c n d) :=
  if sanction v k f c n then
    some (Injury.Selection.provisional .offset n (proven v k f c n d)) else none

theorem penalty (v k f c n d) :
    (consider v k f c n d).map Prod.fst=some n ↔
      f.considered=c ∧ fileRows c.page≠[] ∧
      (∀ r ∈ fileRows c.page, Allowed v k c f.evidence r n) ∧
      c.principal.debtor≠c.principal.creditor ∧ 0<c.principal.units := by
  simp [consider,Injury.Selection.provisional,sanction,admissible_iff,and_assoc]

theorem independent (v k f c n d d') :
    (consider v k f c n d).map Prod.fst=(consider v k f c n d').map Prod.fst := by
  unfold consider
  split <;> rfl

def Established (f : File) (c : Claim) (n : Nat) (d : Option Exhibit) (l : Nat) : Prop :=
  ∃ e b, d=some e ∧ Compensate.assess (hearing c f e)=some b ∧
    Total.same (Compensate.pair (hearing c f e) n b)=true ∧ e.1.units=l

theorem evidence (v k f c n d l) (h : sanction v k f c n=true) :
    proven v k f c n d=some l ↔ Established f c n d l := by
  simp only [sanction,admissible,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at h
  simp only [proven,bind,Option.bind_eq_some,pure,Option.some.injEq]
  constructor
  · rintro ⟨e,t,p,g,rfl⟩
    obtain ⟨b,a,_,_,_,s,_⟩ := (Compensate.rules ..).mp g
    exact ⟨e,b,t,a,s,(Compensate.amounts _ _ _ _ _ g).2.2.1.symm⟩
  rintro ⟨e,b,t,a,s,rfl⟩
  have g : Compensate.judgment v k (hearing c f e) n=some (Compensate.pair (hearing c f e) n b) :=
    (Compensate.rules ..).mpr ⟨b,a,h.1.1.2,h.1.2,h.2,s,rfl⟩
  exact ⟨e,t,_,g,(Compensate.amounts _ _ _ _ _ g).2.2.1⟩

theorem additional (v k f c n d m) :
    consider v k f c n d=some (n,some m) ↔
    sanction v k f c n=true ∧ ∃ l, Established f c n d l ∧ l-n=m := by
  rw [consider,Defects.if_result]
  apply and_congr_right
  intro h
  simp [Injury.Selection.provisional,Option.map_eq_some,← evidence v k f c n d _ h]

theorem absent (v k f c n d) :
    consider v k f c n d=some (n,none) ↔
    sanction v k f c n=true ∧ ¬ ∃ l, Established f c n d l := by
  rw [consider,Defects.if_result]
  apply and_congr_right
  intro h
  simp only [Injury.Selection.provisional,Option.some.injEq,Prod.mk.injEq,true_and,
    ← evidence v k f c n d _ h]
  cases proven v k f c n d <;> simp
end Dogma.Forfeit.Court.Bench.Record.Burden
