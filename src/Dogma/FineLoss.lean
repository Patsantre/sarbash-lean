import Dogma.FineReduction
import Dogma.LossRight



set_option autoImplicit false
namespace Dogma.Forfeit.Court.Bench.Compensate
open Redress
structure Case where
  claim : Claim
  evidence : Proofs
  loss : Loss
  known : Moment
  deriving DecidableEq

def impact (a : Case) : Injury.Impact :=
  ⟨a.claim.page.incident.file,a.loss,a.known⟩

def charge (c : Claim) (n : Nat) : Bond :=
  let b := c.page.calendar.debt
  ⟨c.penalty,b.deal,b.key,.derived b.key,b.debtor,b.creditor,.doAct,.money c.page.papers.coin,n⟩

def pair (a : Case) (n : Nat) (b : Bond) : Total.Pair :=
  let c := a.claim
  ⟨charge c n,b,a.evidence.heard,c.docket,c.docket⟩

def assess (a : Case) :=
  Injury.recovery (impact a) a.evidence.heard a.evidence.heard

def judgment (v : Reading) (k : Minimum) (a : Case) (n : Nat) := do
  let b ← assess a
  let p := pair a n b
  if common v k a.claim a.evidence n && a.claim.principal.debtor != a.claim.principal.creditor &&
      decide (0<a.claim.principal.units) && Total.same p then some p else none

theorem rules (v k a n p) : judgment v k a n=some p ↔
    ∃ b, assess a=some b ∧ common v k a.claim a.evidence n=true ∧
      a.claim.principal.debtor≠a.claim.principal.creditor ∧ 0<a.claim.principal.units ∧
      Total.same (pair a n b)=true ∧ pair a n b=p := by
  simp [judgment,bind,Option.bind_eq_some,and_assoc]

theorem amounts (v k a n p) (h : judgment v k a n=some p) :
    n≤a.claim.original ∧ p.charge.units=n ∧ p.loss.units=a.loss.units ∧
    a.loss.id≠a.claim.penalty ∧ a.loss.currency=a.claim.page.papers.coin ∧
    Interest a.claim.page.incident.file.breach a.evidence.heard a.loss := by
  obtain ⟨b,r,c,_,_,s,rfl⟩ := (rules ..).mp h
  obtain ⟨_,_,_,_,_,i,_,rfl⟩ := (Injury.remedy ..).mp r
  simp only [Total.same,pair,charge,newDuty,impact,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,
    Object.money.injEq,and_assoc] at s
  exact ⟨(accrued _ _ _ _ _ c).2,rfl,rfl,Ne.symm s.1,s.2.2.2.2.2.2.2.2.1.symm,i⟩

def postWith (rule : Total.Excess) (v k a n) (cut : Moment) (xs : List (Item Delivery)) := do
  let p ← judgment v k a n
  if xs.all (fun e => a.evidence.heard.earlier e.time) then Total.pay rule .offset p cut xs
  else none

theorem accountingWith (rule : Total.Excess) (v k a n cut xs z) :
    postWith rule v k a n cut xs=some z ↔
    ∃ p, judgment v k a n=some p ∧ (∀ e ∈ xs, a.evidence.heard.earlier e.time=true) ∧
      a.evidence.heard.through cut=true ∧ Trace.Admissible xs ∧
      ∃ x y, Received p.charge cut xs x ∧ Received p.loss cut xs y ∧
        Total.split rule .offset n a.loss.units x y=z := by
  simp only [postWith,bind,Option.bind_eq_some,Defects.if_result,List.all_eq_true,Total.pay_iff]
  apply exists_congr; intro p
  apply and_congr_right; intro h
  obtain ⟨_,hp,hd,_⟩ := amounts _ _ _ _ _ h
  obtain ⟨b,_,_,_,_,same,rfl⟩ := (rules ..).mp h
  apply and_congr_right; intro m
  have keep : xs.filter (fun e => (pair a n b).since.earlier e.time)=xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have x1 : (pair a n b).since.earlier x.time=true := m x (List.mem_cons_self ..)
      have p1 := ih (fun e j => m e (List.mem_cons_of_mem x j))
      rw [List.filter_cons,x1,if_pos rfl,p1]
  simp only [keep,hp,hd,same,true_and]
  rfl

def post := postWith .common

theorem accounting (v k a n cut xs z) :
    post v k a n cut xs=some z ↔
    ∃ p, judgment v k a n=some p ∧ (∀ e ∈ xs, a.evidence.heard.earlier e.time=true) ∧
      a.evidence.heard.through cut=true ∧ Trace.Admissible xs ∧
      ∃ x y, Received p.charge cut xs x ∧ Received p.loss cut xs y ∧
        Total.split .common .offset n a.loss.units x y=z :=
  accountingWith .common v k a n cut xs z

theorem boundaries (v k a n cut xs z) (h : post v k a n cut xs=some z) :
    ∃ p x y w, judgment v k a n=some p ∧ Received p.charge cut xs x ∧ Received p.loss cut xs y ∧
      postWith .designated v k a n cut xs=some w ∧
      (z.rest<w.rest ↔ (n<x ∧ y<a.loss.units-n) ∨ (a.loss.units-n<y ∧ x<n)) := by
  obtain ⟨p,g,u,c,t,x,y,px,py,rfl⟩ := (accounting ..).mp h
  exact ⟨p,x,y,Total.split .designated .offset n a.loss.units x y,g,px,py,
    (accountingWith ..).mpr ⟨p,g,u,c,t,x,y,px,py,rfl⟩,Total.gap ..⟩

theorem noDouble (v k a n cut xs z) (h : post v k a n cut xs=some z) :
    z.total=max n a.loss.units ∧
    ∃ p x y, judgment v k a n=some p ∧ Received p.charge cut xs x ∧ Received p.loss cut xs y ∧
      (∀ e, ¬ (Qualifies p.charge e ∧ Qualifies p.loss e)) ∧
      z.rest=max n a.loss.units-(x+y) ∧ z.total+z.excess=z.rest+(x+y) := by
  obtain ⟨p,g,_,_,_,x,y,px,py,rfl⟩ := (accounting ..).mp h
  obtain ⟨b,_,_,_,_,s,rfl⟩ := (rules ..).mp g
  obtain ⟨t,r,h,_⟩ := Total.full n a.loss.units x y
  exact ⟨t,_,x,y,g,px,py,fun e => Total.separate _ e s,r,h⟩
end Dogma.Forfeit.Court.Bench.Compensate
