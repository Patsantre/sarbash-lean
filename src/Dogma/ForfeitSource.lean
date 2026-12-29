import Dogma.ForfeitProof


set_option autoImplicit false
namespace Dogma.Forfeit.Law.File.Source
open Obligations.Penalty (Selected)
open Writing (Offer)

inductive Basis where | law | agreement deriving DecidableEq, Repr

def key (x : Page) := x.incident.file.breach.debt

def uniform (o : Offer) :=
  o.subject.all fun p => o.subject.all fun q =>
    decide (p.1.deal=q.1.deal → p.1.key=q.1.key → p.1=q.1)
theorem uniform_iff (o) : uniform o=true ↔
    ∀ p ∈ o.subject, ∀ q ∈ o.subject, p.1.deal=q.1.deal → p.1.key=q.1.key → p.1=q.1 := by
  simp only [uniform,List.all_eq_true,decide_eq_true_eq]

def ruleAt (x : Page) (g : Trigger) (a : Basis) : Ruling :=
  match a with
  | .law =>
    match x.papers.law with
    | none => .absent
    | some s => if enact s (key x) g then floor s.minimum else .absent
  | .agreement =>
    match x.papers.draft with
    | none => .absent
    | some o =>
      if Writing.samePaper o && uniform o && x.papers.proof==Proof.established then
        terms x.view (project o (key x) g) (key x) g .yes
      else .documents

theorem minimum (x g v) : ruleAt x g .law=.chosen v ↔
    ∃ s, x.papers.law=some s ∧ s.subject=key x ∧ within s.cause g=true ∧
      v=⟨.statute,s.minimum⟩ := by
  cases h : x.papers.law with
  | none => simp [ruleAt,h]
  | some s =>
    simp [ruleAt,h,enact,floor]
    split
    · next ok => simp [ok.1,ok.2,eq_comm (a:=v)]
    · next no => exact iff_of_false (by simp) (fun y => no ⟨y.1,y.2.1⟩)

theorem direct (x g a) : ruleAt x g .agreement=.chosen a ↔
    ∃ o, x.papers.draft=some o ∧ Writing.samePaper o=true ∧ uniform o=true ∧
      x.papers.proof=.established ∧ o.debtor=⟨(key x).debtor,true⟩ ∧
      o.creditor=⟨(key x).creditor,true⟩ ∧
      (∃ r ∈ o.subject, r.1=key x ∧ within r.2 g=true) ∧
      o.form≠.oral ∧ o.other=true ∧ a=⟨.contract,o.tariff⟩ := by
  cases h : x.papers.draft with
  | none => simp [ruleAt,h]
  | some o =>
    have rate : (project o (key x) g).tariff=o.tariff := rfl
    cases p : Writing.samePaper o <;> cases u : uniform o <;> cases f : x.papers.proof <;>
      simp [ruleAt,h,p,u,f,terms_iff,covered_iff,rate,and_assoc]

theorem oldLaw (x g a) (ok : ruleAt x g .law=.chosen a) (d : Evidence) :
    decideCase x.view x.papers.law none (key x) g d=[.chosen a] := by
  obtain ⟨s,z,m,p,rfl⟩ := (minimum ..).mp ok
  rw [z]
  exact lawAlone _ _ _ _ _ m p

theorem oldAgreement (x g a) (ok : ruleAt x g .agreement=.chosen a) :
    decideCase x.view none x.papers.draft (key x) g .yes=[.chosen a] := by
  obtain ⟨o,f,p,u,c,_⟩ := (direct ..).mp ok
  simpa [ruleAt,f,p,u,c,decideCase,Option.filter] using ok

def title (x : Page) (g : Trigger) (v : Selected) : Title :=
  ⟨key x,g,x.papers.active,x.papers.untilDay,.money x.papers.coin,v⟩

def issue (x : Page) (a : Basis) : Option Selected := do
  let g ← observed x.incident.late x.incident.file.breach.kind
  let v ← endPrice (key x) g x.papers.active x.papers.untilDay x.papers.coin (ruleAt x g a)
  if (key x).debtor != (key x).creditor && status .business .text v x.incident x.asOf==Evidence.yes
  then some v.chosen else none

def Due (x : Page) (a : Basis) (v : Selected) :=
  ∃ g, observed x.incident.late x.incident.file.breach.kind=some g ∧
    ruleAt x g a=.chosen v ∧ (key x).debtor≠(key x).creditor ∧
    Covered (title x g v) x.incident x.asOf ∧
    Redress.Fault.liable (Redress.Fault.resolve .business .text x.incident.file x.asOf)=.yes

theorem canClaim (x a v) : issue x a=some v ↔ Due x a v := by
  simp only [issue,Due,bind,Option.bind_eq_some,titled]
  constructor
  · rintro ⟨g,m,_,⟨z,w,rfl⟩,r⟩
    split at r
    · next ok =>
      cases r
      simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,right] at ok
      exact ⟨g,m,w,ok⟩
    · cases r
  · rintro ⟨g,m,w,k,p,j⟩
    refine ⟨g,m,title x g v,⟨v,w,rfl⟩,?_⟩
    have e := (right ..).mpr (And.intro p j)
    simp [k,e,title] at *

end Dogma.Forfeit.Law.File.Source
