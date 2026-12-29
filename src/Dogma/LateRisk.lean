import Dogma.LateCalendar
import Dogma.Defects
set_option autoImplicit false
namespace Dogma.Redress.Delay

theorem throughout (c n a b) : continuous .exclusion c n a b=true ↔
    a.earlier b=true ∧ ∀ t, a.through t=true → t.earlier b=true → lateDebt c n t=true := by
  simp only [continuous,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨p,x⟩,o⟩,y⟩,z⟩
    refine ⟨p,fun t u m => ?_⟩
    have clear : paused c n t=false := by
      cases e : paused c n t with
      | false => rfl
      | true =>
        have bad := (overlap c n a b p).mpr ⟨t,u,m,e⟩
        simp [bad] at z
    have alive : openAt c n t=true := by
      simp only [openAt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
      refine ⟨o,fun i k => ?_⟩
      have h := y i k
      cases g : i.1.covers n <;> simp [g,Moment.before_iff,Moment.through_iff] at h ⊢
      simp only [Moment.before_iff] at m; omega
    have d : c.due.earlier t=true := by
      simp only [Moment.before_iff,Moment.through_iff] at u x ⊢; omega
    simp [lateDebt,late,alive,d,clear]
  rintro ⟨p,q⟩
  have first := q a (by simp [Moment.through]) p
  have ⟨al,d,_⟩ := (debtor_iff ..).mp first
  simp only [openAt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at al
  refine ⟨⟨⟨⟨p,d⟩,al.1⟩,?_⟩,?_⟩
  · intro i m
    cases h : i.1.covers n <;> simp [h]
    have early := al.2 i m
    simp [h] at early
    by_cases r : i.2.earlier b=true
    · have g := ((debtor_iff ..).mp (q i.2 (by simp [Moment.through,early]) r)).1
      have u := (List.all_eq_true ..).mp ((Bool.and_eq_true ..).mp g).2 i m
      simp [h,Moment.earlier] at u
    simp only [Moment.before_iff,Moment.through_iff] at r ⊢
    omega
  · simp only [Bool.not_eq_true']
    rw [← Bool.not_eq_true,overlap c n a b p]
    rintro ⟨t,k,h,r⟩
    have x := q t k h
    simp [lateDebt,late,r] at x

inductive Onset where | liable | late deriving Repr, DecidableEq
inductive Treatment where | followsLiability | separateRisk deriving Repr, DecidableEq
structure Casualty where
  debt : Bond
  unit : Nat
  occurred : Moment
  accidental : Bool
  impossible : Bool
  deriving DecidableEq, Repr

def covers (c : Calendar) (p : Part) (t : Moment) :=
  p.fits c.debt.units && p.members.all (fun i => lateDebt c i t)

theorem allParts (c p t) : covers c p t=true ↔
    p.lo<p.hi ∧ p.hi≤c.debt.units ∧ ∀ i, p.lo≤i → i<p.hi → lateDebt c i t=true := by
  simp [covers,Part.fits,List.all_eq_true,part,and_assoc]

def delayLoss (c : Calendar) (p : Part) (a : Fault.File) (t : Moment) (l : Loss) :=
  if c.debt==a.breach.debt && covers c p a.breach.event && a.breach.kind==Breach.missing then Fault.award .business .text a t l else none

theorem delay_iff (c p a t l d) : delayLoss c p a t l=some d ↔
    c.debt=a.breach.debt ∧ covers c p a.breach.event=true ∧ a.breach.kind=.missing ∧
      Fault.award .business .text a t l=some d := by
  unfold delayLoss
  rw [Defects.if_result]
  simp [and_assoc]

def shifted (v : Status) (u : Onset) (c : Calendar) (a : Fault.File)
    (t : Moment) (x : Casualty) :=
  let i := a.breach
  c.debt==i.debt && i.kind == Breach.missing && c.debt.debtor != c.debt.creditor && x.debt==c.debt && x.occurred.through t &&
    x.accidental && x.impossible && !(v==Status.exclusion && paused c x.unit x.occurred) &&
    continuous v c x.unit i.event x.occurred &&
    (u==Onset.late || (lateDebt c x.unit i.event &&
       Fault.liable (Fault.resolve .business .text a t)==Evidence.yes))

theorem shifts (u c a t x) : shifted .exclusion u c a t x=true ↔
    c.debt=a.breach.debt ∧ a.breach.kind=.missing ∧ c.debt.debtor≠c.debt.creditor ∧
    x.debt=c.debt ∧ x.occurred.through t=true ∧
    x.accidental=true ∧ x.impossible=true ∧ paused c x.unit x.occurred=false ∧
    (a.breach.event.earlier x.occurred=true ∧
      ∀ k, a.breach.event.through k=true → k.earlier x.occurred=true → lateDebt c x.unit k=true) ∧
    (u=.late ∨ lateDebt c x.unit a.breach.event=true ∧
      Fault.liable (Fault.resolve .business .text a t)=.yes) := by
  simp [shifted,throughout,and_assoc]

theorem blockedNow (u c a t) (x : Casualty) (h : prevents c x.unit x.occurred=true) :
    shifted .exclusion u c a t x=false := by
  have s : paused c x.unit x.occurred=true := by
    obtain ⟨g,m,k,r,y⟩ := (show ∃ g ∈ c.barriers, affects c.debt x.unit g=true ∧
        ongoing g x.occurred=true ∧ g.prevents=true by simpa [prevents,List.any_eq_true,and_assoc] using h)
    exact (List.any_eq_true ..).mpr ⟨g,m,by simp [k,r,excuse,y]⟩
  simp [shifted,s]

theorem before (v u c) (a : Fault.File) (t) (x : Casualty) (h : x.occurred.through a.breach.event=true) :
    shifted v u c a t x=false := by
  have z : a.breach.event.earlier x.occurred=false := by
    rw [← Bool.not_eq_true]
    simp only [Moment.before_iff,Moment.through_iff] at h ⊢; omega
  simp [shifted,continuous,z]

def exposure (m : Treatment) (cap : Option Nat) (loss : Nat) :=
  if m==.separateRisk then loss else min loss (cap.getD loss)
theorem distinct (k n : Nat) : exposure .separateRisk (some k) n≠exposure .followsLiability (some k) n ↔ k<n := by
  simp [exposure];omega


def overlapCost (timing damage : Bool) (n : Nat) := if timing || damage then n else 0
theorem counted (a b n) : overlapCost a b n≤n ∧ overlapCost true true n=n := by
  cases a <;> cases b <;> simp [overlapCost]
end Dogma.Redress.Delay
