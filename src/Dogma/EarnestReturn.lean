import Dogma.EarnestThree
import Dogma.ImpedimentFate



set_option autoImplicit false
namespace Dogma.Earnest.Restore
open Bargain
open Impediment (Loss Risk Origin Main Later decideAt Scenario)

structure Consent where
  instrument : Key
  subject : Bond
  effective : Moment
  author : Person
  empowered : Bool
  issued : Moment
  seen : Moment

inductive Cause where
  | mutual (acts : List Consent)
  | casualty (initial : Scenario) (loss : Loss) (risk : Risk)

structure Ending where
  id : Key
  atTime : Moment
  cause : Cause

def rest (x : Case) (u : Moment) :=
  { (exchange x).first with units:=x.offer.quantity-received x u }

def approves (x : Case) (e : Ending) (d : Moment) (p : Person) (a : Consent) :=
  a.instrument==e.id && a.subject==rest x e.atTime && a.effective==e.atTime &&
    a.author==p && a.empowered && x.folder.payment.transferred.earlier a.issued &&
    a.issued.through a.effective && a.issued.through a.seen && a.seen.through d

def Agreed (x : Case) (e : Ending) (d : Moment) (xs : List Consent) (p : Person) :=
  ∃ a ∈ xs, a.instrument=e.id ∧ a.subject=rest x e.atTime ∧ a.effective=e.atTime ∧
    a.author=p ∧ a.empowered=true ∧ x.folder.payment.transferred.earlier a.issued=true ∧
    a.issued.through e.atTime=true ∧ a.issued.through a.seen=true ∧ a.seen.through d=true

theorem approves_iff (x e d) (xs : List Consent) (p) :
    xs.any (approves x e d p)=true ↔ Agreed x e d xs p := by
  simp only [List.any_eq_true,Agreed,approves,Bool.and_eq_true,beq_iff_eq,and_assoc]
  constructor <;> rintro ⟨a,m,i,b,f,h,u,v,w,y,z⟩ <;>
    exact ⟨a,m,i,b,f,h,u,v,by simpa only [f] using w,y,z⟩

def origin (x : Case) (u : Moment) (s : Scenario) : Origin :=
  ⟨rest x u,x.folder.payment.transferred,s⟩

def cause (x : Case) (e : Ending) (d : Moment) : Option Outcome :=
  match e.cause with
  | .mutual xs =>
    if xs.any (approves x e d x.offer.buyer) && xs.any (approves x e d x.offer.seller)
      then some .agreement else none
  | .casualty s l r =>
    if l.when==e.atTime &&
        decide (decideAt .tieRemains (origin x e.atTime s) l e.atTime r=some .ended)
      then some .neutral else none

theorem joint (x i u xs d) :
    let e : Ending := ⟨i,u,.mutual xs⟩
    cause x e d=some .agreement ↔
    Agreed x e d xs x.offer.buyer ∧ Agreed x e d xs x.offer.seller := by
  simp only [cause,← approves_iff,Bool.and_eq_true]
  split <;> simp_all <;> assumption

theorem accident (x i u s l r d) :
    cause x ⟨i,u,.casualty s l r⟩ d=some .neutral ↔
      l.when=u ∧ Main (origin x u s) u ∧ Later (origin x u s) l u ∧
      r.debtor=false ∧ r.creditor=false := by
  simp [cause,Impediment.ended]

def prepared (x : Case) (e : Ending) (t d : Moment) :=
  formed x d && supports x e.atTime d && order x t && t.through d &&
    x.folder.payment.transferred.earlier e.atTime && e.atTime.through t &&
    x.log.all (fun a => !a.time.through t || a.time.earlier e.atTime) &&
    decide (received x e.atTime<x.offer.quantity)

def started (x : Case) (u : Moment) (r : Reach) :=
  began r .goods (effect x.offer.id (tender x u) .earnest false) (decide (0<received x u))

theorem started_iff {x e t d} (h : prepared x e t d=true) (r) :
    started x e.atTime r=false ↔ received x e.atTime=0 ∧ r=.obligation := by
  simp only [prepared,Bool.and_eq_true] at h
  have q : 0<tender x e.atTime := ((Paper.earnest ..).mp
     ((supports_iff ..).mp h.1.1.1.1.1.1.2)).2.1
  cases r <;> simp [started,began,effect,q]

def answer (x : Case) (e : Ending) (t d : Moment) (r : Reach) (v : Syntax) := do
  let o ← cause x e d
  if prepared x e t d then some (response v .earnest o (some (started x e.atTime r)))
  else none

theorem restore (x e t d r v) :
    answer x e t d r v=some .refund ↔
      prepared x e t d=true ∧
      (cause x e d=some .agreement ∨ cause x e d=some .neutral) ∧
      ((received x e.atTime=0 ∧ r=.obligation) ∨ cause x e d=some .neutral ∧ v=.detached) := by
  cases h : prepared x e t d with
  | false => cases g : cause x e d <;> simp [answer,h,g]
  | true =>
    cases g : cause x e d <;> simp [answer,h,g,restore_iff,started_iff h]

theorem exclusive (x e t d r v a) :
    answer x e t d r v≠some (.responsible a) := by
  cases e with
  | mk i u k =>
    cases k <;> simp only [answer,cause] <;> split <;>
      simp [liable_iff] <;> split <;> simp [liable_iff]
end Dogma.Earnest.Restore
