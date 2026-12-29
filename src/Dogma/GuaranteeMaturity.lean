import Dogma.GuaranteePauseFile
import Dogma.GuaranteePauseFinish
import Dogma.GuaranteeCopies
import Dogma.GuaranteeAll


set_option autoImplicit false
namespace Dogma.Guarantee.Pause.Maturity
open Guarantee.Call (Request)
open Guarantee.Review (Appearance Inquiry)
structure File where
  copy : Reliance.Delivery
  face : Nat
  request : Request
  linked : Key
  stamps : List Appearance
  paid : Ledger.History
  start : Moment
  duration : Nat
  release : Option Moment
  signs : List Docket.Indication

def docket (x : File) : Docket.Case :=
  ⟨x.copy.sent.text,x.copy.sent.filing,x.face,x.request,[],x.paid,x.start,x.duration,x.release,x.signs⟩
def inquiry (x : File) : Inquiry :=
  let d := x.copy.sent
  ⟨d.text,d.filing,x.linked,x.face,x.stamps,d.filing.required.map (·.kind),
    d.since,d.text.last,Call.Bundle.time d.filing x.request⟩
def reviewed (x : File) :=
  Call.Bundle.ready x.copy x.request x.face &&
    Review.cleared (inquiry x) x.request .demand && Unified.fullFile (inquiry x) x.request
def inWindow (x : File) :=
  (Review.arrived x.request).any fun u =>
    (Review.window .different {} (Reliance.copy x.copy).text.reviewDays u.day).any
      (fun w => decide (x.start.day≤w.last))
def distinct (x : File) (t : Moment) :=
  x.paid.all (fun e => !e.time.through t || e.uid != x.request.main.demand)

theorem time_iff (x t) : (inWindow x && distinct x t)=true ↔
    (∃ u, Review.arrived x.request=some u ∧ ∃ w,
      Review.window .different {} (Reliance.copy x.copy).text.reviewDays u.day=some w ∧
        x.start.day≤w.last) ∧
    ∀ e ∈ x.paid, e.time.through t=true → e.uid≠x.request.main.demand := by
  have p {α : Type} (q : Option α) (r : α → Bool) :
      q.any r=true ↔ ∃ b, q=some b ∧ r b=true := by cases q <;> simp [Option.any]
  have k (a b : Bool) : (!a || b)=true ↔ (a=true → b=true) := by cases a <;> simp
  simp only [Bool.and_eq_true,inWindow,distinct,p,decide_eq_true_eq,List.all_eq_true,k,bne_iff_ne]
def started (x : File) (t : Moment) :=
  reviewed x && x.start.through t && inWindow x && distinct x t &&
    (Docket.assess (docket x)).any (fun r => r.1==Support.yes)

theorem open_iff (x t) : started x t=true ↔
    Call.Bundle.ready x.copy x.request x.face=true ∧
    Review.cleared (inquiry x) x.request .demand=true ∧ Unified.fullFile (inquiry x) x.request=true ∧
    x.start.through t=true ∧ inWindow x=true ∧ distinct x t=true ∧ ∃ n, Docket.assess (docket x)=some (.yes,n) := by
  cases a : Docket.assess (docket x) with
  | none => simp [started,Option.any,a]
  | some v => cases v; simp [started,Option.any,reviewed,a,and_assoc]

def live (x : File) (t : Moment) :=
  Reliance.result x.copy t silent==some (Intake.Result.nominal x.face)
def close (x : File) (t : Moment) :=
  Register.discharge x.copy.sent.text x.copy.sent.filing x.face x.request [] t
    (x.paid.filter (fun e => e.time.through t))

def decideCase (x : File) (v : EndView) (w : Effect) (t : Moment) (n : Nat) :=
  if w=.extinguished ∧ live x t=false then Result.ceased
  else if n=0 then .paid
  else if t.earlier (cutoff v (Docket.suspension (docket x))) then .wait else .pay n

def answer (x : File) (v : EndView) (w : Effect) (t : Moment) :=
  if started x t then
    (close x t).map (fun z => (z.onDemand,decideCase x v w t z.onDemand))
  else none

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
theorem issued (x t) : live x t=true ↔
    Reliance.result x.copy t silent=some (.nominal x.face) := by simp [live]
theorem sameLedger (x t v w b r u s n h)
    (i : answer x v w t=some (b,r)) (j : answer x u s t=some (n,h)) : b=n := by
  cases a : started x t <;> cases z : close x t <;> simp [answer,a,z] at i j
  exact i.1.symm.trans j.1
end Dogma.Guarantee.Pause.Maturity
