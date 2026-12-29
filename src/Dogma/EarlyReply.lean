import Dogma.EarlyTender

set_option autoImplicit false
namespace Dogma.Early.Tender

structure Message where
  debt : Bond
  byWhom : Person
  toWhom : Person
  proposal : Item Delivery
  choice : Response
  deriving Repr, DecidableEq

def linked (f : File) (d : Moment) (e : Item Message) :=
  let b := f.context.claim
  e.deal==b.deal && e.what.debt==b && e.what.byWhom==b.creditor &&
    e.what.toWhom==b.debtor && e.what.proposal==f.proposed &&
    e.what.choice != .pending && f.proposed.time.earlier e.time &&
    e.time.earlier f.terms.start && e.time.through d &&
    e.uid != f.proposed.uid && f.prior.all (fun a => a.uid != e.uid)

def reply (f : File) (d : Moment) (e : Item Message) :=
  if linked f d e then actual f e.what.choice else none

theorem checked (f d e n) :
    reply f d e=some n ↔
    e.deal=f.context.claim.deal ∧ e.what.debt=f.context.claim ∧
    e.what.byWhom=f.context.claim.creditor ∧ e.what.toWhom=f.context.claim.debtor ∧
    e.what.proposal=f.proposed ∧ e.what.choice≠.pending ∧
    f.proposed.time.earlier e.time=true ∧ e.time.earlier f.terms.start=true ∧
    e.time.through d=true ∧ e.uid≠f.proposed.uid ∧ (∀ a∈f.prior,a.uid≠e.uid) ∧
    mayTake f=true ∧ n+(if e.what.choice=.accepted then f.proposed.what.units else 0)=(rest f).units := by
  have g : reply f d e=some n ↔ linked f d e=true ∧ actual f e.what.choice=some n := by
    cases q : linked f d e <;> simp [reply,q]
  simp [g,linked,List.all_eq_true,payment,and_assoc]

theorem voluntary (f d e n) (h : reply f d e=some n) :
    n<(rest f).units ↔ e.what.choice=.accepted := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,p,g⟩ := (checked ..).mp h
  have pos : 0<f.proposed.what.units := by
    obtain ⟨_,_,_,_,_,_,_,k⟩ := (permitted ..).mp p
    exact k.elim (fun u => u.1.2.2.2) (fun u => u.1.2.2.2)
  split at g
  · exact iff_of_true (by omega) (by assumption)
  · exact iff_of_false (by omega) (by assumption)

namespace Tests
def free : Instalments.Policy := ⟨true,false,false,[],.citation,.ordinary⟩
def goods (n : Nat) : File :=
  ⟨cargo,true,⟨cargo.claim,offer.start,[⟨.term,2⟩],free⟩,[],true,
    {offer.act with what:={offer.act.what with units:=n}},2⟩
def answer (n : Nat) (q : Response) : Item Message :=
  ⟨3,2,⟨6,3⟩,⟨cargo.claim,20,10,(goods n).proposed,q⟩⟩
def run (n : Nat) (q : Response) := reply (goods n) ⟨6,3⟩ (answer n q)
def half := goods 50
def yes := answer 50 .accepted
def inspect (e : Item Message) := reply half ⟨6,3⟩ e
def stated := {half with context:={cargo with rules:=[⟨7,.habit,true⟩]}}
def splitAllowed := {free with provisions:=[⟨.terms,7,some 6,some 50⟩]}
def both := {stated with terms:={stated.terms with part:=splitAllowed}}
def must := required .both .illustration

theorem independent :
    counsel .both .illustration cargo false=.resolve ∧
    counsel .both .illustration cargo true=.refrain ∧
    counsel .both .illustration stated.context true=.mayOffer ∧
    counsel .both .illustration Sources.mixed true=.resolve ∧
    mayTake half=true ∧ must half=false ∧ must stated=false ∧
    must {half with terms:=both.terms}=false ∧ must both=true ∧
    run 50 .accepted=some 50 ∧ run 50 .refused=some 100 ∧
    run 50 .pending=none ∧ run 101 .accepted=none ∧ run 100 .accepted=some 0 ∧
    mayTake {half with terms:={half.terms with part:={free with separable:=false}}}=false ∧
    mayTake {half with terms:={half.terms with debt:={cargo.claim with source:=15}}}=false := by
  repeat' first | apply And.intro | rfl

theorem recorded :
    reply half ⟨6,2⟩ yes=none ∧ inspect yes=some 50 ∧
    inspect {yes with what:={yes.what with byWhom:=10}}=none ∧
    inspect {yes with what:={yes.what with toWhom:=11}}=none ∧
    inspect {yes with what:={yes.what with debt:={cargo.claim with source:=6}}}=none ∧
    inspect {yes with uid:=1}=none ∧ inspect {yes with time:=⟨6,2⟩}=none ∧
    reply half ⟨9,0⟩ {yes with time:=offer.start}=none ∧
    inspect (answer 51 .accepted)=none ∧
    consider half .refused true .yes=true ∧ consider half .refused true .unknown=false ∧
    consider half .refused false .yes=false ∧ consider half .accepted true .yes=false ∧
    consider {half with terms:={half.terms with part:={free with inconvenience:=true}}}
      .refused true .yes=false := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Early.Tender
