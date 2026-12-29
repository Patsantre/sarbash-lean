import Dogma.ForfeitSource
import Dogma.ChattelOrder





set_option autoImplicit false
namespace Dogma.Redress.Remedies
open Forfeit.Law.File (Page)
open Forfeit.Law.File.Source (issue Due canClaim)
open Obligations.Penalty (Selected)
open Chattel (Claim Request Harm)

structure Case where
  file : Chattel.File
  rows : List Claim
  subject : Claim
  request : Request
  custody : Chattel.Holding
  page : Page
  loss : Loss
  kind : Harm

structure Report where
  damages : Option Bond
  seizure : Option Chattel.Why
  statutory : Option Selected
  agreed : Option Selected
  deriving DecidableEq

def same (c : Case) :=
  let i := c.page.incident.file.breach
  let b := c.subject.debt
  i.debt==b && i.kind==Breach.missing && c.page.incident.late && c.subject.defaulted &&
  c.subject.high.inside c.subject.low c.subject.due && c.subject.due.earlier i.event &&
  i.event.through c.file.cut && c.page.asOf==c.file.cut && b.debtor==c.file.debtor &&
  b.object==Object.thing c.file.thing && c.subject.thing==c.file.thing &&
  c.page.calendar==(⟨b,c.subject.due,[],[]⟩ : Delay.Calendar)

def separateLoss (c : Case) :=
  if c.kind==Harm.independent then
    Fault.award .business .text c.page.incident.file c.file.cut c.loss
  else none

def take (c : Case) :=
  Chattel.order .direct .impossible c.file c.rows c.subject c.custody c.request

def examine (c : Case) :=
  if same c then some (Report.mk (separateLoss c) (take c)
    (issue c.page .law) (issue c.page .agreement)) else none

theorem claims (c : Case) (r : Report) :
    examine c=some r ↔ same c=true ∧ r.damages=separateLoss c ∧ r.seizure=take c ∧
      r.statutory=issue c.page .law ∧ r.agreed=issue c.page .agreement := by
  cases r
  cases h : same c <;> simp [examine,h,eq_comm]

theorem general (c r z) (h : examine c=some r) :
    r.damages=some z ↔ c.kind=.independent ∧
      Interest c.page.incident.file.breach c.file.cut c.loss ∧
      c.loss.id≠c.subject.debt.key ∧
      Fault.liable (Fault.resolve .business .text c.page.incident.file c.file.cut)=.yes ∧
      newDuty c.page.incident.file.breach c.loss=z := by
  obtain ⟨b,g,_⟩ := (claims ..).mp h
  have eq : c.page.incident.file.breach.debt=c.subject.debt := by
    simp only [same,Bool.and_eq_true,beq_iff_eq,and_assoc] at b
    exact b.1
  rw [g]
  cases k : c.kind <;>
    cases y : Fault.liable (Fault.resolve .business .text c.page.incident.file c.file.cut) <;>
    simp [separateLoss,k,Fault.award,y,cause,eq]

theorem special (c r z) (h : examine c=some r) :
    r.seizure=some z → c.subject.individual=true ∧
      c.request.suit.obligation=c.page.incident.file.breach.debt ∧
      c.request.terms=c.subject.terms ∧ c.subject∈c.rows ∧ Chattel.Right c.file c.subject ∧
      Chattel.byClaim .impossible (c.rows.filter (Chattel.live c.file)) c.subject=some z := by
  obtain ⟨b,_,e,_⟩ := (claims ..).mp h
  simp only [same,Bool.and_eq_true,beq_iff_eq,and_assoc] at b
  rw [e,take,Chattel.order,Chattel.order_iff]
  rintro ⟨_,_,_,_,_,_,a,d,_,m,p,q⟩
  exact ⟨p.2.2.2.2.2.2.1,a.trans b.1.symm,d,m,p,q⟩

theorem penalties (c r z) (h : examine c=some r) :
    (r.statutory=some z ↔ Due c.page .law z) ∧
    (r.agreed=some z ↔ Due c.page .agreement z) := by
  obtain ⟨_,_,_,a,b⟩ := (claims ..).mp h
  rw [a,b,canClaim,canClaim]
  exact ⟨Iff.rfl,Iff.rfl⟩

end Dogma.Redress.Remedies
