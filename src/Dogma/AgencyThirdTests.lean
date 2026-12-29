import Dogma.AgencyRights
import Dogma.SecurityReadingTests
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 30000
namespace Dogma.Agency.Other.Tests
open Actor Foreign Replacement Competition.Selected.Tests
def sendTo (t : Tender) (who : Person := 68) :=
  let x := t.frame.proposal
  {t with frame:={t.frame with proposal:={x with what:={x.what with recipient:=who}}}}
def papers (t : Tender) (c : Recipient.Capacity := .valid) : Recipient.File :=
  ⟨t.frame.principal,[⟨68,20,7,17,c⟩],[],false⟩
def inspect (t : Tender) := duty (papers t) .listed t
def fixedDate := {sale 5 with due:=⟨5,0⟩}
def agent := sendTo (sale 5)
def act := sendTo {sale 5 with frame:=bank true}
def home := sendTo (lessee .enforced)
def occupation := {home with threats:=[leaseRisk lease home.frame .enforced]}

theorem proposals :
    inspect agent=some false ∧ inspect act=some true ∧
    inspect (sendTo sublease)=some true ∧ inspect (sendTo fixedDate)=some true ∧
    inspect (sendTo {fixedDate with due:=⟨5,1⟩})=some false ∧
    inspect (sendTo {fixedDate with selectPerson:=[.law]})=some false ∧
    inspect (sendTo {fixedDate with excuseDelay:=true})=some false ∧
    inspect occupation=some true ∧ inspect home=some false ∧
    inspect {occupation with threats:=[leaseRisk {lease with target:=19} home.frame .enforced]}=some false ∧
    inspect (sendTo fixedDate 30)=none ∧ inspect (sendTo fixedDate 10)=none ∧
    duty (papers act .forged) .listed act=none ∧
    duty (papers occupation) .listed act=none ∧
    inspect (sendTo (service true))=some false := by decide

def paidTo (x : Facts) := {x with t:=sendTo x.t}
def paper37 := {form (paidTo (initiativePayment 37)) with terms:=details}
def names (q : Competition.Selected.File) (c : Recipient.Capacity := .valid) :=
  (right (papers q.f.t c) q).map fun p =>
    (p.predecessor,p.remaining,p.acquired.creditor,p.acquired.debtor,p.acquired.units)
def cover37 := Competition.Both.mk ⟨63,1⟩ ⟨0,0⟩ ⟨0,36⟩
def application (e : Evidence) :=
  let u := paidTo (Benefit.partialHelp e)
  splitMoney (papers u.t) (form u) (dossier u)

theorem collected :
    names paper37=some (20,63,30,10,37) ∧
    names {paper37 with f:=initiativePayment 37}=names paper37 ∧
    names paper37 .forged=none ∧ names {paper37 with f:={paper37.f with received:=false}}=none ∧
    Recipient.routed .author (papers paper37.f.t) paper37.f.t.frame.asDebtor [] ⟨9,1⟩=
      some (settle 100 37) ∧
    names {paper37 with f:=paidTo commissioned}=none ∧
    names {paper37 with f:=paidTo commissioned,transition:=.quotation}=some (20,0,30,10,100) ∧
    cover37∈splitMoney (papers paper37.f.t) paper37 (dossier paper37.f) ∧
    covered40∈application .no ∧ application .conflict=[] := by
  repeat' first | apply And.intro | rfl | decide
end Dogma.Agency.Other.Tests
