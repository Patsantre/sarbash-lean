import Dogma.ReserveRefunds




set_option autoImplicit false
namespace Dogma.Reserve.Income
open Refunds (Case History Resolution decideOn)
open Interest (Term)
structure Inquiry where
  account : Case
  currency : Key
  contract : Term
  perDay : Nat
  overdue : Bool
  penalty : Bool
  excepted : Bool

def term (x : Case) (t : Moment) :=
  let m := beforeEnd t (Refunds.seen x t)
  let f := x.file
  if occurs f.pact f.funding f.trigger m then f.trigger.atTime.day
  else f.pact.untilDay.day

def days (x : Case) (t : Moment) :=
  let m := beforeEnd t (Refunds.seen x t)
  min m.day (min x.file.pact.untilDay.day (term x t)) - x.file.funding.time.day

def period (x : Inquiry) (t : Moment) (v : Rationale) :=
  useFee v x.contract x.account.file.funding.time.day x.account.file.pact.untilDay.day
    (term x.account t) (beforeEnd t (Refunds.seen x.account t)).day

theorem earned (x t v n) :
    period x t v=some n ↔ x.contract≠.unknown ∧
      (((v=.paidUse ∧ x.contract=.silent) ∨ x.contract=.includeFee) ∧ n=days x.account t ∨
       ¬((v=.paidUse ∧ x.contract=.silent) ∨ x.contract=.includeFee) ∧ n=0) := by
  cases h : x.contract <;> cases v <;> simp [h,period,useFee,onlyContract,days] <;> exact eq_comm

structure Result where
  fund : Resolution
  title : Interest.Title
  charge : Option Nat
  lateBasis : Bool
  deriving DecidableEq, Repr

def answer (x : Inquiry) (xs : History) (t : Moment) (v : Rationale) : Option Result := do
  if x.account.file.pact.asset != .money x.currency then none else
  let a ← decideOn x.account xs t
  return ⟨a,paymentTitle x.contract,(period x t v).map (fun n => n*x.perDay),
    late v a.remaining x.overdue x.penalty x.excepted⟩

theorem account (x xs t v y) : answer x xs t v=some y ↔
    x.account.file.pact.asset=.money x.currency ∧ decideOn x.account xs t=some y.fund ∧
    y.title=paymentTitle x.contract ∧ y.charge=(period x t v).map (fun n => n*x.perDay) ∧
    y.lateBasis=late v y.fund.remaining x.overdue x.penalty x.excepted := by
  cases k : decideOn x.account xs t <;> cases y <;>
    by_cases u : x.account.file.pact.asset=.money x.currency <;>
      simp [answer,k,u] <;> simp [eq_comm]
  rintro rfl _ _;rfl

theorem default {x xs t y} (h : answer x xs t .negotiated=some y) :
    (Interest.liable y.title=true ↔ x.contract=.includeFee) ∧
    (x.contract=.silent → y.charge=some 0) ∧
    (x.contract=.includeFee → y.charge=some (days x.account t*x.perDay)) ∧
    (x.contract=.unknown ↔ y.charge=none) := by
  obtain ⟨_,_,u,v,_⟩ := (account ..).mp h
  rw [u,v,onlyContract]
  cases k : x.contract <;> simp [period,useFee,onlyContract,k,days]

theorem delay {x xs t v y} (h : answer x xs t v=some y) :
    y.lateBasis=true ↔ v≠.broadExclusion ∧ 0<y.fund.remaining ∧ x.overdue=true ∧
      (x.penalty=false ∨ x.excepted=true) := by
  rw [((account ..).mp h).2.2.2.2,late_iff]

theorem distinct (x xs t v c) :
    (answer {x with contract:=c} xs t v).map (fun a => (a.fund,a.lateBasis))=
      (answer x xs t v).map (fun a => (a.fund,a.lateBasis)) := by
  simp only [answer]
  split <;> simp
  cases decideOn x.account xs t <;> simp
end Dogma.Reserve.Income
