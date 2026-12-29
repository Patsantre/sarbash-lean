import Dogma.WaitingScope



set_option autoImplicit false
namespace Dogma.Verification.CitizenWait.Share.Scope
open Company Redress.Delay
open Company.Hold (Step)

def actions (r : Reading) (f : File) (x : Item Delivery) (n : Nat) (sig : Bool) (t : Moment) :=
  if openAt (posted f x t sig).calendar n t then menu (focus r f n) t else []

def lag (r : Reading) (b : Bool) (f : File) (x : Item Delivery) (gs : List Gap)
    (n : Nat) (sig : Bool) (t : Moment) : Bool :=
  lateDebt (posted f x t sig).calendar n t &&
    !(canDefer (focus r f n) t && (!b || ready f gs t))

def analyze (r : Reading) (b : Bool) (f : File) (x : Item Delivery) (gs : List Gap)
    (n : Nat) (sig : Bool) (t : Moment) : Option Finding :=
  if matchAt f x t && compatible f n t && f.p.authenticSignature.allows sig && described r f t
    then some ⟨credit f x t sig,actions r f x n sig t,some (lag r b f x gs n sig t)⟩ else none

theorem analyze_iff (r b f x gs n sig t y) : analyze r b f x gs n sig t=some y ↔
    Suitable f x t ∧ Fits f n t ∧ f.p.authenticSignature.allows sig=true ∧ Described r f t ∧
    (⟨credit f x t sig,actions r f x n sig t,some (lag r b f x gs n sig t)⟩ : Finding)=y := by
  simp [analyze,matchAt_iff,compatible_iff,described_iff,and_assoc]

theorem steps_iff (r b f x gs n sig t y s) (v : analyze r b f x gs n sig t=some y) :
    s∈y.steps ↔ y.money.credited≤n ∧ Entitled r f n t ∧
      (s=Step.defer ∨ s=.ask .fromPrincipal ∨ s=.ask .sealed) := by
  obtain ⟨_,fit,_,_,rfl⟩ := (analyze_iff ..).mp v
  have h := fit.2.1
  simp only [actions]
  split
  · rename_i o
    have a := ((residual ..).mp o).1
    simp [allowed,right_iff,a]
  · rename_i o
    rw [residual] at o
    simp [show ¬ (credit f x t sig).credited≤n from fun g => o ⟨g,h⟩]

theorem delay_iff (r b f x gs n sig t y) (v : analyze r b f x gs n sig t=some y) :
    y.delay=some true ↔ Overdue (posted f x t sig).calendar n t ∧
      ¬ (Entitled r f n t ∧ (b=true → Ready f gs t)) := by
  obtain ⟨_,_,_,_,rfl⟩ := (analyze_iff ..).mp v
  have d : lateDebt (posted f x t sig).calendar n t=true ↔
    Overdue (posted f x t sig).calendar n t := debtor_iff ..
  rw [←d,←right_iff,←canDefer_iff,←ready_iff]
  simp only [lag,Option.some.injEq]
  cases lateDebt (posted f x t sig).calendar n t <;> cases canDefer (focus r f n) t <;>
    cases b <;> cases ready f gs t <;> decide

theorem protected_iff (r b f x gs n sig t y) (v : analyze r b f x gs n sig t=some y)
    (d : Overdue (posted f x t sig).calendar n t) :
    y.delay=some false ↔ Step.defer ∈ y.steps ∧ (b=true → Ready f gs t) := by
  have h := delay_iff r b f x gs n sig t y v
  have q := steps_iff r b f x gs n sig t y .defer v
  obtain ⟨_,_,_,_,rfl⟩ := (analyze_iff ..).mp v
  have a := ((residual ..).mp d.1).1
  simp only [d,true_and,Option.some.injEq] at h
  simp only [q,a,true_or,true_and,Option.some.injEq]
  cases z : lag r b f x gs n sig t <;> simp [z] at h ⊢ <;> exact h

theorem old (b f x gs n sig t) (fit : Fits f n t) (sigOk : f.p.authenticSignature.allows sig=true) :
    analyze .whole b f x gs n sig t=checkAt b f x gs n sig t := by
  have a := (compatible_iff ..).mpr fit
  have c : compatible (posted f x t sig) n t=true := a
  have l : canDefer (posted f x t sig) t=canDefer f t := rfl
  have m : menu (posted f x t sig) t=menu f t := rfl
  have g : ready (posted f x t sig) gs t=ready f gs t := rfl
  simp [analyze,checkAt,a,described,sigOk,actions,focus,avail,c,m,lag,lateAt,l,g]

def timeline (r : Reading) (b : Bool) (f : File) (x : Item Delivery) (gs : List Gap)
    (qs : List (Nat × Moment)) :=
  f.p.authenticSignature.options.map fun sig =>
    (sig,qs.map fun q => analyze r b f x gs q.1 sig q.2)

theorem consistent (r b f x gs qs sig ys) : (sig,ys) ∈ timeline r b f x gs qs ↔
    f.p.authenticSignature.allows sig=true ∧
    qs.map (fun q => analyze r b f x gs q.1 sig q.2)=ys := by
  simp [timeline,Evidence.option_iff]
  exact ⟨by rintro ⟨_,a,rfl,q⟩; exact ⟨a,q⟩,fun h => ⟨_,h.1,rfl,h.2⟩⟩
end Dogma.Verification.CitizenWait.Share.Scope
