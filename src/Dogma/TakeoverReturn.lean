import Dogma.TakeoverDemand
import Dogma.SecondaryOpposition




set_option autoImplicit false
namespace Dogma.Assumption.Takeover.Return
open Secondary Secondary.Triangle
structure Grounding where
  text : Text
  who : Person
  against : Person
  paid : Money
  assessed : Moment
  right : Evidence

def unchanged (x : Case) (p : Payment) (q : Opposition.Request) :=
  p.x.demand.time.through q.bill.time &&
  effective x.scope x.text x.signed q.bill.time==some (dateOf p.x.file)

def proper (x : Case) (p : Payment) (g : Grounding) (q : Opposition.Request) :=
  g.text==x.text && g.who==x.text.ref.original && g.against==x.text.ref.incoming &&
    g.paid==p.actual && p.actual.time.through g.assessed && g.assessed.through q.bill.time &&
    unchanged x p q

def Same (x : Case) (p : Payment) (g : Grounding) (q : Opposition.Request) :=
  g.text=x.text ∧ g.who=x.text.ref.original ∧ g.against=x.text.ref.incoming ∧
    g.paid=p.actual ∧ p.actual.time.through g.assessed=true ∧ g.assessed.through q.bill.time=true ∧
    p.x.demand.time.through q.bill.time=true ∧
    Made x.scope x.text x.signed q.bill.time (dateOf p.x.file)

inductive EvidenceOf where
  | basis (status : Evidence)
  | defence (status : Evidence)
  deriving Repr,DecidableEq

def ask (x : Case) (v : Warning.Horizon) (p : Payment) (a : Notice.File)
    (g : Grounding) (q : Opposition.Request) (m : Opposition.Objection) :=
  if belongs x p.x.file p.x.demand.time && proper x p g q then
    if g.right==.yes then (Opposition.ask v p a q m).map EvidenceOf.defence
    else some (.basis g.right)
  else none

theorem address (x p g q) : proper x p g q=true ↔ Same x p g q := by simp [proper,Same,unchanged,made,and_assoc]
theorem review (x v p a g q m e) : ask x v p a g q m=some (.defence e) ↔
    Chain x p.x.file p.x.demand.time ∧ Same x p g q ∧ g.right=.yes ∧
    Opposition.ask v p a q m=some e := by
  cases h : belongs x p.x.file p.x.demand.time <;>
    cases k : proper x p g q <;> cases r : g.right <;>
    simp [ask,←linked,←address,h,k,r,Option.map_eq_some']

theorem parties (x v p a g q m e) (h : ask x v p a g q m=some (.defence e)) :
    ∀ y∈x.signed,y.text=x.text → y.time.through q.bill.time=true →
       y.who=x.text.ref.creditor ∨ y.who=x.text.ref.incoming := by
  obtain ⟨_,⟨_,_,_,_,_,_,_,u⟩,_⟩ := (review ..).mp h
  exact twoOnly x _ _ u

theorem transfer (x v p a g q m) : ask x v p a g q m=some (.defence .yes) ↔
    Chain x p.x.file p.x.demand.time ∧ Same x p g q ∧ g.right=.yes ∧
    (∃ f,ledger p p.x.file.relation.debt.units=some f ∧ Opposition.Addressed p a f q) ∧
    Opposition.Earlier p m ∧ m.heldThen=.yes ∧ Notice.Attendance.acts v p a=some false := by
  rw [review,Opposition.transfer]
  apply and_congr_right;intro ch
  have w : Warning.defaultRoute p.x.file.relation.basis=.recourse := by rw [ch.2.1];rfl
  simp [w]

theorem roles (x v p a g q m) (h : ask x v p a g q m=some (.defence .yes)) :
    ∃ t,consequence p=some (.recourse t) ∧ q.bill.what.creditor=x.text.ref.original ∧
    q.bill.what.debtor=x.text.ref.incoming ∧ m.holder=x.text.ref.incoming ∧
    m.opponent=x.text.ref.creditor ∧ t.paid=p.actual.uid ∧
    q.bill.what.amount≤t.amount ∧ t.amount≤p.actual.what.units ∧
    t.amount≤x.text.subject.units ∧
    (∃ r,grant x p.x=some r) := by
  obtain ⟨ch,_,_,w⟩ := (review ..).mp h
  obtain ⟨t,k,l,u,b,e,j,_⟩ := Opposition.holder w
  obtain ⟨_,_,f,d,r,_,_,m1,m2,_⟩ := onlyAfter k
  obtain ⟨_,_,c,_⟩ := (acquired ..).mp k
  obtain ⟨_,_,z,s,_⟩ := (closed ..).mp c
  have y := (path ..).mpr ⟨ch,s⟩
  obtain ⟨_,_,_,_,owner,credit,_⟩ := addressedTo _ _ _ y
  rw [ch.2.1] at d m2
  exact ⟨t,k,e.trans (f.trans owner),j.trans (u.trans d),u.trans d,b.trans credit,
    r,l,m1,m2,z,y⟩
end Dogma.Assumption.Takeover.Return
