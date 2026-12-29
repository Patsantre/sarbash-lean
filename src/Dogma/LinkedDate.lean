import Dogma.AdvanceMora
import Dogma.FixedOffer




set_option autoImplicit false
namespace Dogma.ExchangeTime.Linked
open Timing Timing.Fixed

structure Contract where
  x : Exchange
  complete : Bool
  startAmount : Nat
  days : Nat
  deriving Repr, DecidableEq

def tape (f : Contract) (t : Moment) := f.x.advance.paid.filter (fun e => e.time.through t)
def basis (f : Contract) := {f.x.advance.claim with units:=f.startAmount}
def permitted (f : Contract) (t : Moment) :=
  let a := f.x.advance.claim
  let b := f.x.principal
  f.complete && t.through f.x.advance.cut && joined f.x &&
    a.creditor != a.debtor && a.source==b.source && a.basis==.agreement && b.basis==.agreement &&
    a.conduct==.doAct && b.conduct==.doAct && 0<b.units &&
    0<f.startAmount && f.startAmount≤a.units && 0<f.days && Trace.ordered (tape f t)

theorem admissible (f t) : permitted f t=true ↔
    f.complete=true ∧ t.through f.x.advance.cut=true ∧ Connected f.x ∧
    f.x.advance.claim.creditor≠f.x.advance.claim.debtor ∧
    f.x.advance.claim.source=f.x.principal.source ∧ f.x.advance.claim.basis=.agreement ∧
    f.x.principal.basis=.agreement ∧ f.x.advance.claim.conduct=.doAct ∧
    f.x.principal.conduct=.doAct ∧ 0<f.x.principal.units ∧
    0<f.startAmount ∧ f.startAmount≤f.x.advance.claim.units ∧
    0<f.days ∧ Trace.Admissible (tape f t) := by
  simp [permitted,joined_iff,Trace.ordered_iff,and_assoc]

def scheduled (f : Contract) (t : Moment) :=
  if permitted f t then some (Advance.waiting (basis f) t (tape f t) f.days) else none

theorem dated (f t w) : scheduled f t=some (some w) ↔
    permitted f t=true ∧ ∃ e,Advance.Trigger (basis f) t (tape f t) e ∧
      w.start=e.time.day+1 ∧ w.last=e.time.day+f.days := by
  cases h : permitted f t
  · simp [scheduled,h]
  · have a : 0<f.days := by
      have q := h
      simp only [permitted,Bool.and_eq_true,decide_eq_true_eq] at q
      exact q.1.2
    simp [scheduled,h,Advance.period_iff,a]

theorem waiting (f t) : scheduled f t=some none ↔
    permitted f t=true ∧ ¬∃ e,Advance.Trigger (basis f) t (tape f t) e := by
  have z : ¬(∃ e,Advance.Trigger (basis f) t (tape f t) e) ↔
      Advance.threshold (basis f) t (tape f t)=none := by
    simp only [← Advance.threshold_iff]
    cases Advance.threshold (basis f) t (tape f t) <;> simp
  rw [z]
  cases h : permitted f t
  · simp [scheduled,h]
  · have a : 0<f.days := by
      have q := h
      simp only [permitted,Bool.and_eq_true,decide_eq_true_eq] at q
      exact q.1.2
    cases y : Advance.threshold (basis f) t (tape f t) <;> simp [scheduled,h,Advance.waiting,a,y]

def term (f : Contract) (w : Window) : Term :=
  ⟨.agreement,f.x.principal,.days w.start w.last⟩
def offer (f : Contract) (e : Quality.Event) (sites : List Standard.Rule) : Record :=
  ⟨f.x.principal,sites,tape f e.act.time,f.complete,e.act,e.place⟩


def response (f : Contract) (e : Quality.Event) (sites : List Standard.Rule) (a : Reply) :=
  if e.received=(a==.received) then
    ((scheduled f e.act.time).bind id).bind fun w =>
      answer (offer f e sites) (term f w) a
  else none

theorem assessed (f e sites a b c) : response f e sites a=some (b,c) ↔
    e.received=(a==.received) ∧ b=e.received ∧ c=(a==.refused) ∧
    permitted f e.act.time=true ∧
    ∃ p, Advance.Trigger (basis f) e.act.time (tape f e.act.time) p ∧
      within (offer f e sites) (term f (after p.time.day f.days))=true := by
  have q (w) : (scheduled f e.act.time).bind id=some w ↔
      scheduled f e.act.time=some (some w) := by
    cases scheduled f e.act.time <;> simp
  by_cases r : e.received=(a==.received)
  · simp only [response,r,if_true,true_and,Option.bind_eq_some,q,dated,Fixed.outcome]
    constructor
    · rintro ⟨w,⟨u,p,h,s,l⟩,k,x,y⟩
      have eq : w=after p.time.day f.days := by
        cases w
        simp only at s l
        rw [s,l]
        rfl
      exact ⟨x,y,u,p,h,eq ▸ k⟩
    · rintro ⟨x,y,u,p,h,k⟩
      exact ⟨after p.time.day f.days,⟨u,p,h,rfl,rfl⟩,k,x,y⟩
  · simp [response,r]

theorem delayCreditor (f e sites a) : response f e sites a=some (false,true) ↔
    a=.refused ∧ e.received=false ∧ permitted f e.act.time=true ∧
    ∃ p, Advance.Trigger (basis f) e.act.time (tape f e.act.time) p ∧
      within (offer f e sites) (term f (after p.time.day f.days))=true := by
  cases a <;> cases y : e.received <;> simp [assessed,y]

end Dogma.ExchangeTime.Linked
