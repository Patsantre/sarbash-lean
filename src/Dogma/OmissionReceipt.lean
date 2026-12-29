import Dogma.ProofOfOmission
set_option autoImplicit false
namespace Dogma.Redress.Actors.Dated
open Defects
open Fault.Trials (day)

inductive Inquiry where
  | moreEvidence
  | recorded
  | review (amount : Option Bond)
  deriving DecidableEq, Repr

def testOmission (complete : Bool) (c : Case) (e : Link) (a : Dossier) (l : Loss) (p : Person) :=
  if arrived c then Inquiry.recorded
  else if complete then .review (costOf c (.omission e) a l p)
  else .moreEvidence

theorem omission_iff (full c e a l p b) :
    testOmission full c e a l p=.review (some b) ↔
    full=true ∧ arrived c=false ∧ costOf c (.omission e) a l p=some b := by
  cases full <;> cases h : arrived c <;> simp [testOmission,h]

theorem blocks (c : Case) (m : arrived c=true) (e a l p) :
    costOf c (.omission e) a l p=none := by
  cases k : costOf c (.omission e) a l p with
  | none => rfl
  | some b =>
    have v := ((supported ..).mp k).2.1
    simp [against,because,absence,m] at v

theorem wrongAgreement (c : Case) (h : c.frame.proposal.deal≠c.frame.principal.deal) (e a l p) :
    testOmission true c e a l p=.review (costOf {c with delivered:=false} (.omission e) a l p) := by
  simp [testOmission,arrived,h,costOf,against,because,absence,linked,atDeadline,subjectOf,causeAt]

namespace ReceiptCases
def visible := {delivered with asOf:=day 11}
def alter (u : Item Delivery) := {visible with frame:={visible.frame with proposal:=u}}
def paid := visible.frame.proposal
def alien := alter {paid with deal:=18}

def answer (c : Case) (full := true) :=
  match testOmission full c appointment (proof c subject 10) (harm c) 10 with
  | .recorded => (true,true,none)
  | .moreEvidence => (false,false,none)
  | .review b => (false,true,b.map Bond.units)

theorem cases :
    answer visible=(true,true,none) ∧ answer visible false=(true,true,none) ∧
    arrived alien=false ∧ linked alien appointment=true ∧ because alien appointment=some 10 ∧
    answer alien=(false,true,some 40) ∧ answer alien false=(false,false,none) ∧
    answer (alter {paid with what:={paid.what with forKey:=17}})=(false,true,some 40) ∧
    answer (alter {paid with what:={paid.what with recipient:=34}})=(false,true,some 40) ∧
    answer (alter {paid with what:={paid.what with units:=1}})=(true,true,none) ∧
    answer (alter {paid with what:={paid.what with units:=101}})=(true,true,none) ∧
    answer (alter {paid with what:={paid.what with units:=0}})=(false,true,some 40) ∧
    answer (alter {paid with time:=⟨11,1⟩})=(false,true,some 40) ∧
    answer {alien with otherStatute:=true}=(false,true,none) := by
  repeat' first | apply And.intro | rfl
end ReceiptCases
end Dogma.Redress.Actors.Dated
