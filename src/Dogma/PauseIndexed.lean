import Dogma.GuaranteeNumbered
import Dogma.GuaranteeMaturity


set_option autoImplicit false
namespace Dogma.Guarantee.Review.Numbered
open Guarantee.Call (Request Annexure)
def complete (x : Inquiry) (f : Request) :=
  inspect x f .demand && allPapers x f
theorem complete_iff (x f) : complete x f=true ↔
    Inspected x f .demand ∧
    ∀ a ∈ f.main.annexes, a.conforms=some true ∧ Record x .demand f a.kind := by
  simp only [complete,Bool.and_eq_true,inspect_iff,all_iff]

theorem each (x f) (h : complete x f=true) (a : Annexure) (m : a ∈ f.main.annexes)
    (i) (j : i<size x .demand f a.kind) :
    ∃ s ∈ x.stamps, selected .demand f s=true ∧ s.exhibit=a.kind ∧ s.slot=i ∧
      s.form=true ∧ s.contents=true ∧ s.particulars=true ∧
      s.dated≤lastDate x f .demand ∧ ∀ d, x.since=some d → d≤s.dated :=
  individual x .demand f a.kind (((complete_iff ..).mp h).2 a m).2 i j
end Dogma.Guarantee.Review.Numbered

namespace Dogma.Guarantee.Pause.Indexed
open Maturity (File inquiry inWindow distinct docket live close decideCase)
open Review.Numbered (complete)
def started (x : File) (t : Moment) :=
  Call.Bundle.ready x.copy x.request x.face && complete (inquiry x) x.request &&
    x.start.through t && inWindow x && distinct x t &&
    (Docket.assess (docket x)).any (fun r => r.1==Support.yes)

theorem open_iff (x t) : started x t=true ↔
    Call.Bundle.ready x.copy x.request x.face=true ∧ complete (inquiry x) x.request=true ∧
    x.start.through t=true ∧ inWindow x=true ∧ distinct x t=true ∧
    ∃ n, Docket.assess (docket x)=some (.yes,n) := by
  cases a : Docket.assess (docket x) with
  | none => simp [started,Option.any,a]
  | some v => cases v; simp [started,Option.any,a,and_assoc]

def answer (x : File) (v : EndView) (w : Effect) (t : Moment) :=
  if started x t then
    (close x t).map (fun z => (z.onDemand,decideCase x v w t z.onDemand))
  else none

theorem handoff (x t v w) (h : started x t=Maturity.started x t) :
    answer x v w t=Maturity.answer x v w t := by simp only [answer,Maturity.answer,h]

theorem due (x v w t b n) : answer x v w t=some (b,.pay n) ↔
    started x t=true ∧ (w=.submitted ∨ live x t=true) ∧
    t.earlier (cutoff v (Docket.suspension (docket x)))=false ∧ 0<n ∧
    ∃ z, close x t=some z ∧ z.onDemand=n ∧ b=n := by
  cases h : started x t
  · simp [answer,h]
  cases q : close x t with
  | none => simp [answer,h,q]
  | some z =>
    cases w <;> cases a : live x t <;>
      cases c : t.earlier (cutoff v (Docket.suspension (docket x))) <;>
      simp [answer,h,q,decideCase,a,c] <;> split <;> simp_all <;> omega

theorem lapse (x v t z) (h : started x t=true) (p : live x t=false)
    (k : close x t=some z) :
    answer x v .extinguished t=some (z.onDemand,.ceased) := by
  simp [answer,h,k,decideCase,p]
theorem amount (x v w t b n) (h : answer x v w t=some (b,.pay n)) :
    let g := x.copy.sent.text
    let es := x.paid.filter (fun e => e.time.through t)
    b=n ∧ n=min (x.face-Ledger.total (Ledger.allowed g t) es)
      (x.request.requested-Ledger.total (Ledger.applyTo g x.request.main.demand t) es) ∧
    Trace.Admissible es := by
  obtain ⟨_,_,_,_,z,q,e,p⟩ := (due ..).mp h
  obtain ⟨_,a,_,u,k⟩ := (Register.discharge_iff ..).mp q
  exact ⟨p,e.symm.trans (k.trans (congrArg (fun r => min r _) u)),a⟩

theorem inspected (x v w t b r) (h : answer x v w t=some (b,r)) :
    complete (inquiry x) x.request=true := by
  by_cases p : started x t=true
  · exact ((open_iff ..).mp p).2.1
  · simp [answer,p] at h
end Dogma.Guarantee.Pause.Indexed
