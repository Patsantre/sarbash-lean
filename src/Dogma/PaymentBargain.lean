import Dogma.PaymentBargainValue
import Dogma.ReserveIncome




set_option autoImplicit false
namespace Dogma.Reserve.PaymentBargain
open Refunds (History Resolution)
open Income (Inquiry Result)

structure Report where
  income : Result
  initial : Option Duty
  noGround : Nat
  explanation : Option (Attribution × Nat)
  priceDelta : Option Int
  otherBenefit : Option Nat
  beforeUseFee : Option Int
  afterUseFee : Option Int
  deriving Repr, DecidableEq

def describe (x : Inquiry) (t : Moment) (b : Negotiation) (y : Result) : Report :=
  ⟨y, principal y.fund, unsupported x.account.file.funding y.fund,
   ifWithheld x.account t y.fund, difference b, otherValue b, beforeFee b, afterFee b y.charge⟩



def assess (x : Inquiry) (xs : History) (t : Moment) (b : Negotiation) : Option Report :=
  (Income.answer x xs t .negotiated).map (describe x t b)



theorem title_for_deposit (c : Interest.Relation) (m : Interest.monetary c = true)
    (l : c.law = .silent) (p : c.purpose = .securityDeposit) :
    Interest.title .citation c = paymentTitle c.contract ∧
    (Interest.liable (Interest.title .citation c) = true ↔ c.contract = .includeFee) := by
  have e : Interest.title .citation c = paymentTitle c.contract := by
    cases k : c.contract <;>
      simp [Interest.title,Interest.provides,Interest.rejects,m,l,p,k] <;> rfl
  exact ⟨e,by rw [e,onlyContract]⟩



def UseTerms (x : Inquiry) (t : Moment) (y : Result) : Prop :=
  (x.contract = .silent ∧ y.title = .exceptDeposit ∧ y.charge = some 0) ∨
  (x.contract = .excludeFee ∧ y.title = .excluded ∧ y.charge = some 0) ∨
  (x.contract = .unknown ∧ y.title = .insufficient ∧ y.charge = none) ∨
  (x.contract = .includeFee ∧ y.title = .specialContract ∧
    y.charge = some (Income.days x.account t * x.perDay))

def Delay (x : Inquiry) (z : Resolution) : Prop :=
  0 < z.remaining ∧ x.overdue = true ∧ (x.penalty = false ∨ x.excepted = true)

theorem income_iff (x xs t y) :
    Income.answer x xs t .negotiated = some y ↔
    x.account.file.pact.asset = .money x.currency ∧ Record x.account xs t y.fund ∧
    UseTerms x t y ∧ (y.lateBasis = true ↔ Delay x y.fund) := by
  rw [Income.account,record_iff]
  apply and_congr_right'
  apply and_congr_right'
  rw [← and_assoc]
  apply and_congr
  · cases k : x.contract <;> simp [UseTerms,Income.period,useFee,onlyContract,k,Income.days] <;> intro _ <;> rfl
  · rw [Bool.eq_iff_iff,late_iff]
    simp [Delay]

theorem zero_iff {x xs t y} (h : Income.answer x xs t .negotiated = some y) :
    y.charge = some 0 ↔ x.contract = .silent ∨ x.contract = .excludeFee ∨
    (x.contract = .includeFee ∧ (Income.days x.account t = 0 ∨ x.perDay = 0)) := by
  rcases ((income_iff ..).mp h).2.2.1 with
    ⟨c,_,e⟩ | ⟨c,_,e⟩ | ⟨c,_,e⟩ | ⟨c,_,e⟩ <;> simp [c,e,Nat.mul_eq_zero]



def Specification (x : Inquiry) (xs : History) (t : Moment) (b : Negotiation) (r : Report) : Prop :=
  let a := x.account
  let z := r.income.fund
  (a.file.pact.asset = .money x.currency ∧ Record a xs t z ∧
    UseTerms x t r.income ∧ (r.income.lateBasis = true ↔ Delay x z)) ∧
  (∀ d, r.initial = some d ↔ Released a t ∧ d.byWhom = a.file.funding.payee ∧
    d.forWhom = a.file.funding.payer ∧ 0 < d.amount ∧
    spent a t + z.detail.toOther + d.amount = a.file.funding.sent) ∧
  r.noGround = z.remaining ∧
  (∀ v n, r.explanation = some (v,n) ↔
    (Released a t ∧ 0 < n ∧
      spent a t + z.detail.toOther + Refunds.received a xs t + n = a.file.funding.sent) ∧
    (v = .author ↔ a.file.pact.untilDay.earlier (cutoff a t) = true ∧
      occurs a.file.pact a.file.funding a.file.trigger (cutoff a t) = false ∧ a.redirect = .none)) ∧
  (∀ d, r.priceDelta = some d ↔ ∃ p, b.prices = some p ∧ (p.reference : Int) = p.agreed + d) ∧
  (∀ n, r.otherBenefit = some n ↔ Valued b n) ∧
  (∀ s, r.beforeUseFee = some s ↔ Balance b s) ∧
  (∀ s, r.afterUseFee = some s ↔ ∃ f, r.income.charge = some f ∧ Balance b (s - f))

private theorem sameOption {α : Type} {a b : Option α}
    (h : ∀ n, a = some n ↔ b = some n) : a = b := by
  cases a with
  | none => cases b with
    | none => rfl
    | some n => cases (h n).mpr rfl
  | some n => exact ((h n).mp rfl).symm

theorem assess_iff (x xs t b r) :
    assess x xs t b = some r ↔ Specification x xs t b r := by
  rw [assess,Option.map_eq_some']
  constructor
  · rintro ⟨y,h,rfl⟩
    have ok := ((Income.account ..).mp h).2.1
    exact ⟨(income_iff ..).mp h,principal_iff ok,(outstanding ok).1,enrichment_iff ok,
      difference_iff b,other_iff b,before_iff b,after_iff b y.charge⟩
  · rintro ⟨g,a,c,e,d,v,w,u⟩
    have h := (income_iff x xs t r.income).mpr g
    have ok := ((Income.account ..).mp h).2.1
    refine ⟨r.income,h,?_⟩
    cases r
    simp only [describe,Report.mk.injEq]
    exact ⟨trivial,sameOption fun n => (principal_iff ok n).trans (a n).symm,
      (outstanding ok).1.trans c.symm,
      sameOption fun ⟨i,n⟩ => (enrichment_iff ok i n).trans (e i n).symm,
      sameOption fun n => (difference_iff b n).trans (d n).symm,
      sameOption fun n => (other_iff b n).trans (v n).symm,
      sameOption fun n => (before_iff b n).trans (w n).symm,
      sameOption fun n => (after_iff b _ n).trans (u n).symm⟩



theorem preserves (x xs t b) :
    (assess x xs t b).map Report.income = Income.answer x xs t .negotiated := by
  cases e : Income.answer x xs t .negotiated <;> simp [assess,e,describe]



theorem price_open {x xs t b r} (h : assess x xs t b = some r) (p : Option Prices) :
    ∃ s, assess x xs t {b with prices:=p} = some s ∧ s.income = r.income ∧
      s.priceDelta = p.map (fun a => (a.reference : Int) - a.agreed) := by
  have g := preserves x xs t b
  rw [h] at g
  exact ⟨describe x t {b with prices:=p} r.income,by rw [assess,← g]; rfl,rfl,rfl⟩

def common (r : Report) :=
  (r.income.fund,r.initial,r.noGround,r.explanation,r.priceDelta,r.otherBenefit,r.beforeUseFee)


theorem change_clause (x : Inquiry) (xs t b) (s : Interest.Term) :
    (assess {x with contract:=s} xs t b).map (fun r => (common r,r.income.lateBasis)) =
    (assess x xs t b).map (fun r => (common r,r.income.lateBasis)) := by
  simp only [assess,Income.answer]
  split <;> cases Refunds.decideOn x.account xs t <;> rfl


theorem change_delay (x : Inquiry) (xs t b) (w : Bool) :
    (assess {x with overdue:=w} xs t b).map
        (fun r => (common r,r.income.title,r.income.charge,r.afterUseFee)) =
    (assess x xs t b).map (fun r => (common r,r.income.title,r.income.charge,r.afterUseFee)) := by
  simp only [assess,Income.answer]
  split <;> cases Refunds.decideOn x.account xs t <;> rfl



theorem one_debt {x xs t b r v n} (h : assess x xs t b = some r)
    (e : r.explanation = some (v,n)) :
    0 < n ∧ r.noGround = n ∧ r.income.fund.remaining = n ∧
    r.initial = some ⟨x.account.file.funding.payee,x.account.file.funding.payer,
      r.income.fund.paid + n⟩ ∧
    r.income.fund.detail.used + r.income.fund.detail.toOther + r.income.fund.paid + n =
      x.account.file.funding.sent := by
  obtain ⟨⟨_,g,_⟩,d,c,u,_⟩ := (assess_iff ..).mp h
  obtain ⟨⟨a,pos,k⟩,_⟩ := (u v n).mp e
  have ok := (record_iff ..).mpr g
  obtain ⟨⟨j,⟨_,_,_,_,sum⟩ | ⟨na,_⟩⟩,p,w⟩ := allocation ok
  · rw [← p] at k
    exact ⟨pos,by omega,by omega,(d _).mpr ⟨a,rfl,rfl,Nat.add_pos_right _ pos,by
      simp only; omega⟩,by omega⟩
  · exact (na a).elim

end Dogma.Reserve.PaymentBargain
