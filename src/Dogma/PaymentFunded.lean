import Dogma.PaymentBargainMoney



set_option autoImplicit false
namespace Dogma.Reserve.PaymentBargain.Money.Funded
open Income (Inquiry)
open Refunds (History)

def during (x : Inquiry) (t : Moment) :=
  let a := x.account
  given a.file.pact a.file.funding (cutoff a t) &&
    a.discharge.all fun d => !d.through t || a.file.born.through d

def Timely (x : Inquiry) (t : Moment) :=
  let a := x.account
  given a.file.pact a.file.funding (cutoff a t)=true ∧
    ∀ d, a.discharge=some d → d.through t=true → a.file.born.through d=true

theorem time (x t) : during x t=true ↔ Timely x t := by
  unfold during Timely
  dsimp only
  cases x.account.discharge with
  | none => simp [Option.all]
  | some d =>
    cases k : d.through t <;> simp [Option.all,k]

def zero (x : Inquiry) (t : Moment) :=
  if during x t then Money.zero x t else none
def title (x : Inquiry) (t : Moment) :=
  if during x t then Money.titleOnly x t else none

theorem citation (x t n) : zero x t=some n ↔ Timely x t ∧
    linked x t=true ∧ (x.contract=.silent ∨ x.contract=.excludeFee) ∧ n=0 := by
  cases h : during x t <;> simp [zero,h,←time,Money.citation]

theorem basis (x t) : title x t=some (paymentTitle x.contract) ↔
    Timely x t ∧ linked x t=true := by
  cases h : during x t <;> cases p : linked x t <;>
    simp [title,Money.titleOnly,←time,h,p]

theorem actual (x xs t b r) (a : Money.report x xs t b=some r) :
    zero x t=Money.zero x t ∧ title x t=some r.income.title := by
  have c := (Money.full ..).mp a
  have d := c.2.1.2.1.1
  have valid := (time x t).mpr ⟨d.2.1,d.1⟩
  rcases c.2.1.2.2.1 with ⟨u,v,_⟩|⟨u,v,_⟩|⟨u,v,_⟩|⟨u,v,_⟩ <;>
    simp [zero,title,Money.titleOnly,valid,c.1,u,v] <;> rfl

theorem noFee {x t n} (a : zero x t=some n) :
    n=0 ∧ title x t=some (if x.contract=.silent then .exceptDeposit else .excluded) ∧
    Income.period x t .negotiated=some 0 ∧
    ∀ xs b r, Money.report x xs t b=some r → r.income.charge=some 0 := by
  obtain ⟨m,h,w,rfl⟩ := (citation ..).mp a
  have g := (Money.citation ..).mpr ⟨h,w,rfl⟩
  exact ⟨rfl,by rw [title,if_pos ((time ..).mpr m)];exact (Money.noFee x t g).1,
    (Money.noFee x t g).2,fun _ _ _ k => Money.charge k g⟩
end Dogma.Reserve.PaymentBargain.Money.Funded
