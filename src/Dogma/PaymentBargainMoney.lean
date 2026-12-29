import Dogma.PaymentBargain



set_option autoImplicit false
namespace Dogma.Reserve.PaymentBargain.Money
open Refunds (Case History)
open Income (Inquiry)

def linked (x : Inquiry) (t : Moment) :=
  let f := x.account.file
  f.pact.asset==.money x.currency && given f.pact f.funding t && matchClaim f.pact f.due

theorem bound (x t) :
    linked x t=true ↔
    let f := x.account.file
    f.pact.asset=.money x.currency ∧ given f.pact f.funding t=true ∧
    f.due.id=f.pact.debt ∧ f.due.debtor=f.pact.giver ∧ f.due.creditor=f.pact.holder ∧
    f.due.asset=f.pact.asset ∧ eligible f.due.asset f.due.basis=true := by
  simp [linked,matchClaim,and_assoc]

def report (x : Inquiry) (xs : History) (t : Moment) (b : Negotiation) :=
  if linked x t then assess x xs t b else none

theorem full (x xs t b r) :
    report x xs t b=some r ↔ linked x t=true ∧ Specification x xs t b r := by
  cases k : linked x t <;> simp [report,k,assess_iff]

def reason (x : Inquiry) (xs : History) (t : Moment) :=
  if linked x t then
    (Refunds.decideOn x.account xs t).bind (ifWithheld x.account t)
  else none

theorem together (x xs t b) :
    (report x xs t b).bind (fun r => r.explanation)=reason x xs t := by
  cases h : linked x t with
  | false => simp [h,report,reason]
  | true =>
    have a := ((bound ..).mp h).1
    simp only [report,reason,h,if_true,assess,Income.answer,a,ne_eq,not_true_eq_false,
      bne_self_eq_false, Bool.false_eq_true,if_false]
    cases Refunds.decideOn x.account xs t <;> rfl

theorem attribution (x xs t v n) : reason x xs t=some (v,n) ↔
    linked x t=true ∧ ∃ z, Record x.account xs t z ∧
      (Released x.account t ∧ 0<n ∧ spent x.account t + z.detail.toOther +
        Refunds.received x.account xs t + n = x.account.file.funding.sent) ∧
      (v=.author ↔ x.account.file.pact.untilDay.earlier (cutoff x.account t)=true ∧
        occurs x.account.file.pact x.account.file.funding x.account.file.trigger
          (cutoff x.account t)=false ∧ x.account.redirect=.none) := by
  cases h : linked x t with
  | false => simp [reason,h]
  | true =>
    simp only [reason,h,if_true,true_and,Option.bind_eq_some]
    constructor
    · rintro ⟨z,k,a⟩
      exact ⟨z,(record_iff ..).mp k,(enrichment_iff k v n).mp a⟩
    · rintro ⟨z,k,a⟩
      have p := (record_iff ..).mpr k
      exact ⟨z,p,(enrichment_iff p v n).mpr a⟩

def titleOnly (x : Inquiry) (t : Moment) :=
  if linked x t then some (paymentTitle x.contract) else none

def zero (x : Inquiry) (t : Moment) : Option Nat :=
  if linked x t && (x.contract==.silent || x.contract==.excludeFee) then some 0 else none

theorem citation (x t n) : zero x t=some n ↔
    linked x t=true ∧ (x.contract=.silent ∨ x.contract=.excludeFee) ∧ n=0 := by
  cases h : linked x t <;> cases k : x.contract <;> simp [zero,h,k,eq_comm (a:=n)]

theorem noFee (x t) (h : zero x t=some 0) :
    titleOnly x t=some (if x.contract=.silent then .exceptDeposit else .excluded) ∧ Income.period x t .negotiated=some 0 := by
  obtain ⟨k,c,_⟩ := (citation ..).mp h
  constructor
  · rcases c with e|e <;> rw [titleOnly,if_pos k,e] <;> rfl
  · rw [Income.earned]
    rcases c with e|e <;> simp [e]

theorem charge {x xs t b r} (u : report x xs t b=some r) (h : zero x t=some 0) :
    r.income.charge=some 0 := by
  have p := ((full ..).mp u).2.1
  have q := (income_iff ..).mpr p
  have a := ((Income.account ..).mp q).2.2.2.1
  rw [a,(noFee _ _ h).2]
  simp
end Dogma.Reserve.PaymentBargain.Money
