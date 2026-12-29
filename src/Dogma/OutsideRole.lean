import Dogma.TenderLedger
import Dogma.TransferExtent




set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace Dogma.OutsideRole
open Replacement FullThird Revision

def opening (q : Integrated.Request) (atStart : Moment) (i : Key) : Life.Event :=
  ⟨i,q.input.story.raw.terms.debt,atStart.day,atStart.pos,.opened⟩

def free (r : Actor.Frame) (t : Life.Terms) :=
  r.proposal.what.giver != t.surety && r.proposal.what.giver != t.incoming

def matchesTape (q : Integrated.Request) (f : Facts) (atStart : Moment) (i : Key) :=
  let h := q.input.story.raw
  let r := f.t.frame
  linked r h.terms && free r h.terms &&
  r.principal.deal == h.terms.debt && f.received &&
  atStart.earlier r.proposal.time && decide (r.proposal.time.day ≤ h.asOf) &&
  i != r.proposal.uid && h.events == [opening q atStart i,Foundations.toLedger (asCash r)]

def SameTape (q : Integrated.Request) (f : Facts) (atStart : Moment) (i : Key) :=
  let h := q.input.story.raw
  let r := f.t.frame
  Linked r h.terms ∧ r.proposal.what.giver ≠ h.terms.surety ∧
    r.proposal.what.giver ≠ h.terms.incoming ∧ r.principal.deal = h.terms.debt ∧
    f.received = true ∧ atStart.earlier r.proposal.time = true ∧
    r.proposal.time.day ≤ h.asOf ∧ i ≠ r.proposal.uid ∧
    h.events = [opening q atStart i,Foundations.toLedger (asCash r)]

theorem match_iff (q : Integrated.Request) (f : Facts) (atStart : Moment) (i : Key) :
    matchesTape q f atStart i = true ↔ SameTape q f atStart i := by
  simp [matchesTape,SameTape,linked_iff,free,and_assoc]

structure Entry where
  q : Integrated.Request
  openedAt : Moment
  initial : Key
  facts : Facts
  limits : Limits
  attrs : Attributes

def answer (e : Entry) (v : Reading) (p : Integrated.Policy) :=
  let f := e.facts
  (Integrated.evaluate e.q p,
   if matchesTape e.q f e.openedAt e.initial && consistent f then
     some (f.bond.units-f.paid,solution v f,issue v f e.limits e.attrs)
   else none)

theorem inspect_iff (e : Entry) (v : Reading) (p : Integrated.Policy)
    (left : Nat) (a : View) (r : Option Portion) :
    (answer e v p).2 = some (left,a,r) ↔
    SameTape e.q e.facts e.openedAt e.initial ∧ Coherent e.facts ∧
    left + e.facts.paid = e.facts.bond.units ∧ solution v e.facts = a ∧
    issue v e.facts e.limits e.attrs = r := by
  simp only [answer,← match_iff,← consistent_iff]
  split
  · next h =>
    rw [Bool.and_eq_true] at h
    have g := (match_iff _ _ _ _).mp h.1
    have b := (paid_bounds e.facts ⟨g.1.1,g.1.2.1,g.2.2.2.2.1⟩).2
    have k : e.facts.bond.units - e.facts.paid = left ↔ left + e.facts.paid = e.facts.bond.units := by omega
    simp [h.1,h.2,k]
  · next h =>
    rw [Bool.and_eq_true] at h
    exact ⟨(fun z => by cases z),fun ⟨u,z,_⟩ => False.elim (h ⟨u,z⟩)⟩

def rules : Life.Model.Rules :=
  {release:=.establishedUnlessDeclined,afterRefusal:=.residual,
   wording:=.contextual,priority:=.unresolved,contractualConsent:=true,
   reading:=Life.Surety.contextual,funds:=.ownExpense,offsetBy:=.counterparty}

def paid (who : Nat) : Life.Event := ⟨2,17,1,2,.paid who 1 2 1⟩
def request (who : Nat) : Integrated.Request :=
  let input : Revision.Input :=
    ⟨⟨⟨⟨17,1,2,3,4,2,true⟩,1,[⟨1,17,1,1,.opened⟩,paid who]⟩,some 1,rules⟩,{},{}⟩
  Integrated.Tests.recorded input

def independent : Facts :=
  let f : Actor.Frame :=
    ⟨⟨17,17,1,.agreement,2,1,.doAct,.money 1,2⟩,
      ⟨2,17,⟨1,2⟩,⟨17,5,1,.money 1,1⟩⟩,[],[]⟩
  {t:={Foreign.sale 1 with frame:=f},received:=true,independentInterest:=true}

def donated : Facts := {independent with gift:=some ⟨5,2,17,true,true⟩,independentInterest:=false}
def own : Facts := {independent with own:=some ⟨⟨20,19,1,.agreement,5,2,.doAct,.money 1,1⟩,1,2⟩}
def entry (f : Facts) : Entry := ⟨request 5,⟨1,1⟩,1,f,{},details⟩

def old (f : Facts) :=
  (answer (entry f) .explanation Integrated.strict).1.map (·.answer.principal.book.remaining)
def inspect (e : Entry) (v : Reading) :=
  (answer e v Integrated.strict).2.map fun a =>
    (a.1,a.2.1,a.2.2.map fun y => (y.acquired.creditor,y.acquired.debtor,y.acquired.units))

theorem closed_roles :
    old independent = .error (.history (.primary (.original (.chronology
      (.atEvent 1 (paid 5) (.wrongPerson .payer 5)))))) ∧
    old independent = old donated ∧ old donated = old own := by
  repeat' first | apply And.intro | rfl

def mismatched : Facts :=
  let r := independent.t.frame
  let f := {r with
    principal:={r.principal with key:=18,deal:=18}
    proposal:={r.proposal with deal:=18,what:={r.proposal.what with forKey:=18}}}
  {independent with t:={independent.t with frame:=f}}

theorem fifth :
    inspect (entry independent) .explanation = some (1,.entitled 1,some (5,2,1)) ∧
    inspect (entry donated) .explanation = some (1,.noTransfer,none) ∧
    inspect (entry own) .explanation = some (1,.noTransfer,none) ∧
    inspect (entry own) .quotation = some (1,.entitled 1,some (5,2,1)) ∧
    inspect (entry donated) .quotation = some (1,.entitled 1,some (5,2,1)) ∧
    inspect {entry independent with limits:={monetaryPartBan:=true}} .explanation =
      some (1,.entitled 1,none) ∧
    inspect (entry mismatched) .explanation = none ∧
    inspect {entry independent with q:=request 4} .explanation = none ∧
    inspect {entry independent with openedAt:=⟨1,2⟩} .explanation = none ∧
    inspect (entry {independent with received:=false}) .explanation = none := by
  repeat' first | apply And.intro | rfl
end Dogma.OutsideRole
