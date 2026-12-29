import Dogma.RiskOrders
import Dogma.RiskEvidence


set_option autoImplicit false
namespace Dogma.Indemnify.Increase.Tax

structure Refusal where
  owner : Person
  agency : Person
  investigation : Key
  denied : Moment
  document : Option Moment
  submitted : Option Moment
  link : Bool
  amount : Nat
  degree : Option Redress.Fault.Degree
  finding : Redress.Fault.Finding
  deriving Repr, DecidableEq

def relates (a : Agreement) (i : Incident) (x : Refusal) :=
  a.group.claimant.person == x.owner && i.target == x.owner &&
    i.risk == Risk.tax x.agency && i.key == x.investigation && i.date == x.denied &&
    x.denied.through x.finding.atTime && a.rate == Rate.fraction 10000 none &&
    own .direct a.subject && occurs .both .included a i i.date &&
    Dossier.external a x.agency x.owner

def omission (x : Refusal) :=
  x.document.any (·.earlier x.denied) && !x.submitted.any (·.through x.denied) && x.link

def contribution (x : Refusal) : Contribution :=
  ⟨x.owner,x.investigation,x.degree,omission x,x.amount,false,x.finding⟩

theorem available_iff (a i x close s) (h : relates a i x=true) :
    proof .claimant a i (contribution x) close s = .yes ↔
      (∃ d, x.document=some d ∧ d.earlier x.denied=true) ∧
      (¬∃ t, x.submitted=some t ∧ t.through x.denied=true) ∧ x.link=true ∧ 0<x.amount ∧
      x.degree=some .deliberate ∧ x.finding.atTime.through (Redress.Fault.record close s)=true ∧
      x.finding.fact=.yes := by
  simp only [relates,Bool.and_eq_true,beq_iff_eq,and_assoc] at h
  have a1 := h.1
  have a2 := h.2.2.2.1
  rw [intentional]
  cases d : x.document <;> cases t : x.submitted <;>
    simp [contribution,omission,d,t,a1,a2,Option.any,and_assoc]

def decideReduction (a : Agreement) (i : Incident) (l : Loss) (x : Refusal) (w : Window)
    (close : Option Moment) (j : Option Decision) := do
  if !(relates a i x && matching .direct a i l && x.finding.atTime.through w.seen &&
      l.known.through x.finding.atTime && j.all (fun (q : Decision) => l.known.through q.known)) then none else
    let n ← obligationAmount .both .included {w with attribution:=.direct} a i [l] .afterReturns
    if x.amount > n then none else
    return review .claimant ⟨a,i,true,close,contribution x,j⟩ n (n-x.amount) w.seen

open Indemnify.Trials
def personal := {tax with group:=commercial,target:=2,subject:=.own 20}
def refusal : Refusal :=
  ⟨2,8,12,day 5,some (day 4),none,true,15,some .deliberate,⟨day 18,.yes⟩⟩
def judgment : Decision := ⟨31,12,7,60,45,day 20⟩
def test (x : Refusal) (a := personal) (j := some judgment) :=
  decideReduction a (Indemnify.Trials.event a) (loss a 32 60) x window (some (day 19)) j

theorem taxPapers :
    test refusal = some (.confirmed 45) ∧ test refusal personal none = some .waiting ∧
    test refusal tax = none ∧ test {refusal with owner:=3} = none ∧
    test {refusal with agency:=7} = none ∧ test {refusal with investigation:=20} = none ∧
    test {refusal with degree:=some .simple} = some .clash ∧
    test {refusal with document:=some (day 6)} = some .clash ∧
    test {refusal with submitted:=some (day 4)} = some .clash ∧
    test {refusal with link:=false} = some .clash ∧
    test {refusal with amount:=14} = some .clash ∧
    test {refusal with submitted:=some (day 4)} personal none = some (.confirmed 60) := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Increase.Tax
