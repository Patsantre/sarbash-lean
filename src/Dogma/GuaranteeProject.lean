import Dogma.GuaranteeSettleTests
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 18000
namespace Dogma.Guarantee.Settlement
open Guarantee.Call Guarantee.Review Guarantee.Ledger
open Obligations.IndependentGuarantee (Quantity)




structure Site where
  work : Bond
  due : Bond
  payment : Item Dogma.Delivery
  back : Advance

def paidFor (s : Site) (r : Order) (t : Moment) :=
  let b:=s.back.debt
  let w:=s.work
  let d:=s.due
  b.basis==Ground.agreement && w.basis==Ground.agreement && d.basis==Ground.agreement &&
    b.source==w.source && w.source==d.source &&
    b.deal==r.contract && w.deal==b.deal && d.deal==b.deal &&
    w.key != d.key && w.key != b.key && d.key != b.key &&
    w.debtor==b.debtor && w.creditor==b.creditor && w.conduct==Mode.doAct &&
    (match w.object with | .work _ => true | _ => false) && decide (0<w.units) &&
    d.debtor==b.creditor && d.creditor==b.debtor && d.object==b.object &&
    d.direct s.payment && s.payment.time.through t &&
    s.payment.what.units==s.back.paid && d.units==s.back.paid

def applied (v : Nomination) (g : Undertaking) (s : Site) (r : Order)
    (x : Demand) (event : Key) (feed : Feed) (t : Moment) :=
  paidFor s r t && triggered v g s.back r x event feed t

def SameSite (s : Site) (r : Order) (t : Moment) :=
  let b:=s.back.debt
  let w:=s.work
  let d:=s.due
  b.basis=.agreement ∧ w.basis=.agreement ∧ d.basis=.agreement ∧
    b.source=w.source ∧ w.source=d.source ∧
    b.deal=r.contract ∧ w.deal=b.deal ∧ d.deal=b.deal ∧
    w.key ≠ d.key ∧ w.key ≠ b.key ∧ d.key ≠ b.key ∧
    w.debtor=b.debtor ∧ w.creditor=b.creditor ∧ w.conduct=.doAct ∧
    (∃ k, w.object=.work k) ∧ 0<w.units ∧
    d.debtor=b.creditor ∧ d.creditor=b.debtor ∧ d.object=b.object ∧
    Qualifies d s.payment ∧ s.payment.time.through t=true ∧
    s.payment.what.units=s.back.paid ∧ d.units=s.back.paid

theorem site_iff (s r t) : paidFor s r t=true ↔ SameSite s r t := by
  have work (w : Object) : (match w with | .work _ => true | _ => false)=true ↔
      ∃ k, w=.work k := by cases w <;> simp
  simp only [paidFor,SameSite,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    decide_eq_true_eq,direct_iff,work,and_assoc]

theorem applied_iff (v g s r x k f t) : applied v g s r x k f t=true ↔
    SameSite s r t ∧ issue v g s.back.debt r=true ∧ s.back.givenBack<s.back.paid ∧
    called g x=true ∧ x.event=k ∧ s.back.givenBack=0 ∧ x.amount=s.back.paid ∧
    s.back.debt.conduct=Mode.doAct ∧ s.back.debt.units=s.back.paid ∧
    (∃ c, s.back.debt.object=Object.money c ∧ g.object=.money c) ∧
    g.issued.through t=true ∧ t.day≤g.last ∧ Settlement.Calculates f t.day g.quantity s.back.paid := by
  rw [applied,Bool.and_eq_true,site_iff,return_iff]

theorem notAPlea (v g s r x k f t valid) :
    applied v g {s with back:={s.back with valid:=valid}} r x k f t=
    applied v g s r x k f t := rfl

namespace Trial
def site : Site :=
  ⟨{builder with key:=13,object:=.work 3,units:=1},
    {builder with key:=12,debtor:=1,creditor:=2},
    ⟨18,7,⟨3,1⟩,⟨12,1,2,.money 1,100⟩⟩,proceeds true 0⟩
def reached (s : Site) := applied .applicant bank s order bill 14 silent ⟨9,1⟩
def change (b : Bond) := reached {site with back:={site.back with debt:=b}}

theorem example170 :
    reached site=true ∧ change {builder with basis:=.injury}=false ∧
    change {builder with source:=99}=false ∧ change {builder with deal:=99}=false ∧
    reached {site with work:={site.work with object:=.service 3}}=false ∧
    reached {site with payment:={site.payment with what:={site.payment.what with recipient:=3}}}=false ∧
    reached {site with payment:={site.payment with time:=⟨9,2⟩}}=false ∧
    reached {site with back:=proceeds false 0}=true ∧
    reached {site with back:=proceeds true 1}=false := by
  repeat' first | apply And.intro | rfl
end Trial

end Dogma.Guarantee.Settlement
