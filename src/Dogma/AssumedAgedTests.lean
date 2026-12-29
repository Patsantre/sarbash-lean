import Dogma.AssumedAged
set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 29000
namespace Dogma.Assumption.Defence.Aged.Tests
open Obligations.DebtAssumption
open Defence.Tests (file invoice)
open Price (invoiceFor)
def t : Time := ⟨5,1⟩
def ask : Plea := ⟨21,1,7,t⟩
def old : Plea := ⟨21,1,6,⟨3,1⟩⟩
def last : Time := ⟨10,0⟩
def transferred (ps : List Plea) (due:=1) (bar:=3) (new:=4) : Defence.File :=
  let f:=file .release 100 due
  {f with facts:=Trials.gathered f.agreement new,pleas:=ps, debt:={f.debt with exercise:={f.debt.exercise with firstDayTimeBarred:=some bar}}}
def assess (ps : List Plea) (c:=t) := decided (transferred ps) c last none
def yes := some (100,Obligations.ClaimTransfer.Enforceability.enforceable,invoiceFor 100)
def no := some (100,Obligations.ClaimTransfer.Enforceability.timeBarred,(none : Price.Demand))
theorem own :
    assess []=yes ∧ assess [old]=yes ∧ assess [ask] ⟨5,0⟩=yes ∧
    assess [ask]=no ∧ assess [old,ask]=no ∧
    assess [{ask with raised:=⟨3,3⟩}]=yes ∧
    assess [{ask with raised:=⟨4,0⟩}]=no ∧
    assess [{ask with plaintiff:=2}]=yes ∧
    assess [{ask with debt:=22}]=yes ∧
    assess [{ask with respondent:=6}]=yes ∧
    assess [ask] ⟨3,3⟩=some (100,.enforceable,none) := by
  repeat' first | apply And.intro | rfl

def business (ps : List Plea) (p:=7) (d:=t) (amt:=10) (k:=24) : Defence.File :=
  let f := transferred ps 3 4 5
  {f with journal:=[⟨21,k,d,.external ⟨p,1,8,amt,.principal⟩⟩]}
def hearing (f : Defence.File) (b:=some (invoice 60)) (plead:=true) :=
  (Price.review f ⟨f.agreement.ref,[]⟩ b ⟨6,0⟩ last plead).toOption.map fun v =>
    (v.beforeDeliveryReview,v.hearing.map fun a => (a.remaining,a.againstIncoming))
def rest := some (invoiceFor 90,some (90,invoiceFor 50))
theorem delivery :
    hearing (business [])=rest ∧ hearing (business [old])=rest ∧
    hearing (business [ask])=some (none,some (90,none)) ∧
    hearing (business [] 6 ⟨4,2⟩)=rest ∧ hearing (business [] 6)=none ∧
    hearing (business [] 7 ⟨4,2⟩)=none ∧
    hearing (business []) none=some (invoiceFor 90,none) ∧
    hearing (business []) (some {invoice 60 with delivered:=[]})=
      some (invoiceFor 90,some (90,none)) ∧
    hearing (business []) (some (invoice 100))=some (invoiceFor 90,some (90,invoiceFor 90)) ∧
    hearing (business []) (some {invoice 60 with currency:=9})=none ∧
    hearing (business []) (some (invoice 60 29))=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Defence.Aged.Tests
