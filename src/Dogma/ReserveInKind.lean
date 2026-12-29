import Dogma.ReserveIncome
import Dogma.ReserveRefundProof
import Dogma.ReserveHistory


set_option autoImplicit false
namespace Dogma.Reserve.InKind
open Refunds (Case)

def covers (f : File) (t : Moment) :=
  given f.pact f.funding t && matchClaim f.pact f.due && f.due.basis==.delivery

def Itemized (f : File) (t : Moment) :=
  given f.pact f.funding t=true ∧ f.due.basis=.delivery ∧ f.due.id=f.pact.debt ∧
  f.due.debtor=f.pact.giver ∧ f.due.creditor=f.pact.holder ∧ f.due.asset=f.pact.asset ∧
  Transferable f.due.asset

theorem exact (f t) : covers f t=true ↔ Itemized f t := by
  by_cases h : f.due.basis=.delivery
  · simp [covers,Itemized,h,delivery _ _ h,and_assoc]
  · simp [covers,Itemized,h]

def returnFile (x : Case) (xs : Refunds.History) (t : Moment) :=
  if covers x.file t then Refunds.decideOn x xs t else none
def changes (f : File) (p : Steps.Policy) (xs : Steps.History) (t : Moment) :=
  if covers f t && !occurs f.pact f.funding f.trigger t then Steps.evaluate f.pact f.funding p xs t else none

theorem sameReturns (x xs t z) :
    returnFile x xs t=some z ↔ Itemized x.file t ∧ Refunds.decideOn x xs t=some z := by
  cases k : covers x.file t <;> simp [returnFile,←exact,k]
theorem sameSteps (f p xs t y) : changes f p xs t=some y ↔
    Itemized f t ∧ occurs f.pact f.funding f.trigger t=false ∧ Steps.Plan f.pact f.funding p xs t y := by
  cases k : covers f t <;> cases u : occurs f.pact f.funding f.trigger t <;>
    simp [changes,←exact,k,u,Steps.reports]

theorem security {x xs t z} (h : returnFile x xs t=some z) :
    Transferable x.file.funding.asset ∧ x.file.due.asset=x.file.funding.asset ∧
    z.detail.used+z.detail.toOther+z.detail.held+z.paid+z.remaining=x.file.funding.sent := by
  obtain ⟨⟨a,_,_,_,_,k,v⟩,b⟩ := (sameReturns ..).mp h
  have g := k.trans ((given_iff ..).mp a).2.2.2.2.2.2.1.symm
  exact ⟨g ▸ v,g,(Refunds.conservation b).2.2.2⟩

theorem noMoney {x t} (h : Itemized x t) (c : Key) : x.pact.asset ≠ .money c := by
  obtain ⟨_,_,_,_,_,k,v⟩ := h
  intro eq
  have u := (identified ..).mpr v
  simp [k,eq,eligible] at u

theorem noFee (q : Income.Inquiry) (xs t v) (h : covers q.account.file t=true) :
    Income.answer q xs t v=none := by
  have a := noMoney ((exact ..).mp h) q.currency
  simp [Income.answer,a]

theorem identifiedReturn {x xs t z} (h : returnFile x xs t=some z)
    {e : Item Refunds.Receipt} (a : Refunds.counts x.file.pact e=true) :
    e.what.asset=x.file.due.asset ∧ e.what.sender=x.file.due.creditor ∧
    e.what.recipient=x.file.due.debtor := by
  obtain ⟨⟨_,_,_,i,j,k,_⟩,_⟩ := (sameReturns ..).mp h
  obtain ⟨_,_,s,r,g,_⟩ := (Refunds.linked ..).mp a
  exact ⟨g.trans k.symm,s.trans j.symm,r.trans i.symm⟩
end Dogma.Reserve.InKind
