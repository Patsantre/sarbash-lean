import Dogma.MercyEarned

set_option autoImplicit false
namespace Dogma.MercyEvent.Earned
open Forfeit Forfeit.Law.File Forfeit.Law.File.Fine Forfeit.Court
open Forfeit.Court.Bench (Claim)

theorem nominal (c : Claim) (h : Baseline c) : amount c = some c.original := by
  obtain ⟨a,b,d⟩ := h
  have applyRow (r) (m : r ∈ fileRows c.page) :
      triggered c.page=true ∧ Owes c r c.original := by
    obtain ⟨q,x,k,v,e,t,i,y,f⟩ := d r m
    obtain ⟨g,u,_⟩ := (offered ..).mp k
    have fix : 0<q.title.chosen.tariff.fine ∧ q.title.chosen.tariff.dailyBps=0 ∧
        q.title.chosen.tariff.totalCap=none := by
      simpa only [fixed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
        Option.isNone_iff_eq_none,and_assoc] using u
    exact ⟨g,q,x,⟨e,t,i,y,f⟩,fix.2.1,y.symm ▸ fix.1,v,by simp [net,fix.2.2,y]⟩
  refine (amount_iff ..).mpr ⟨a,?_,b,fun r m => (applyRow r m).2⟩
  cases u : fileRows c.page with
  | nil => contradiction
  | cons r rs => exact (applyRow r (by simp [u])).1

def charged (h : History) (n : Nat) : History := {h with claim:={h.claim with original:=n}}

def receipts (h : History) :=
  Trace.ordered h.payments && h.payments.all fun e =>
    h.claim.missed.earlier e.time && e.time.through (cut h) && (fee h).direct e

def Receipts (h : History) :=
  Trace.Admissible h.payments ∧ ∀ e ∈ h.payments, h.claim.missed.earlier e.time=true ∧
    e.time.through (cut h)=true ∧ Qualifies (fee h) e

theorem receipts_iff (h) : receipts h=true ↔ Receipts h := by
  simp [receipts,Receipts,Trace.ordered_iff,List.all_eq_true,direct_iff,and_assoc]

def afterBreach (h : History) (x : Event) :=
  if receipts h && h.claim.missed.earlier (eventDate x) then
    match x with
    | .amount a => if addressed h a then after h a else none
    | .express p xs => bargain h p xs
    | .notice a => notify h a
  else none

def Subsequent (h : History) (x : Event) (z : Report) :=
  Receipts h ∧ h.claim.missed.earlier (eventDate x)=true ∧ match x with
  | .amount a => Addressed h a ∧ Later h a z
  | .express p xs => Signed h p xs z
  | .notice a => Letter h a z

theorem next_iff (h x z) : afterBreach h x=some z ↔ Subsequent h x z := by
  cases x <;> simp only [afterBreach,Subsequent,Defects.if_result,Bool.and_eq_true,
    receipts_iff,addressed_iff,after_iff,bargain_iff,notify_iff,and_assoc]

def settle (h : History) (x : Event) :=
  (amount h.claim).bind fun n => afterBreach (charged h n) x

theorem settle_iff (h x z) : settle h x=some z ↔
    ∃ n, Accrued h.claim n ∧ Subsequent (charged h n) x z := by
  simp only [settle,Option.bind_eq_some,amount_iff,next_iff]

def example132 (h : History) (x : Event) (signs : Redress.Fault.Finding) :=
  if h.claim.missed.earlier signs.atTime &&
      Redress.Fault.visible signs (eventDate x)==Evidence.yes then settle h x else none

theorem illustration (h x s z) : example132 h x s=some z ↔
    h.claim.missed.earlier s.atTime=true ∧ s.atTime.through (eventDate x)=true ∧
    s.fact=.yes ∧ ∃ n, Accrued h.claim n ∧ Subsequent (charged h n) x z := by
  cases t : s.atTime.through (eventDate x) <;>
    simp [example132,Defects.if_result,Redress.Fault.visible,t,settle_iff,and_assoc]

theorem original (h x) (base : Baseline h.claim)
    (late : h.claim.missed.earlier (eventDate x)=true) : settle h x=evaluate h x := by
  have old := (certified_iff _).mpr base
  have eq : charged h h.claim.original=h := rfl
  rw [settle,nominal _ base]
  change afterBreach (charged h h.claim.original) x=_
  rw [eq,afterBreach,late,evaluate,valid,old]
  cases x with
  | amount a =>
    have no : a.signed.earlier h.claim.missed=false := by
      rw [←Bool.not_eq_true]
      intro b
      have j := Moment.trans b late
      simp [Moment.before_iff,eventDate] at j
    simp [negotiate,no,receipts]
  | _ => simp [receipts]

theorem smaller (h p xs z) (k : settle h (.express p xs)=some z) :
    z.arose ≤ h.claim.original ∧ z.received+z.forgiven+z.due=z.arose ∧
    0<z.due ∧ (z.way=.pact p.signed ∨ z.way=.refused p.signed) := by
  obtain ⟨n,b,_,_,s⟩ := (settle_iff ..).mp k
  have upper := (value _ _ b).2.1
  change Signed (charged h n) p xs z at s
  rcases s.2.2.2 with ⟨_,w,f,_,a,_,i,j⟩|⟨_,_,w,f,_,a,_,i,j⟩ <;>
    change z.arose=n at f <;> rw [a,Nat.add_zero] at i
  · exact ⟨f.symm ▸ upper,i,j,.inl w⟩
  · exact ⟨f.symm ▸ upper,i,j,.inr w⟩
end Dogma.MercyEvent.Earned
