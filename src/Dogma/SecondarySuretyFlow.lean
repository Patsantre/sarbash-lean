import Dogma.SecondarySurety
set_option autoImplicit false
namespace Dogma.Personal.Transfer.SuretyOutcome
open Secondary.Triangle

def valid (c : Cover) (p : Payment) :=
  let a := p.x.file.relation
  c.i.route==.subsidiary && a.basis==.security true && a.debt==c.original &&
  a.additional==c.i.surety && a.opened.day==c.i.effectiveFrom &&
  c.i.activeOn p.x.demand.time.day &&
  a.bound==min c.original.units ((c.i.totalPaymentLimit).getD c.original.units) &&
  p.x.file.facts.principal.term==.on c.terms.due

def Same (c : Cover) (p : Payment) :=
  let a := p.x.file.relation
  c.i.route=.subsidiary ∧ a.basis=.security true ∧ a.debt=c.original ∧
  a.additional=c.i.surety ∧ a.opened.day=c.i.effectiveFrom ∧
  c.i.activeOn p.x.demand.time.day=true ∧
  a.bound=min c.original.units ((c.i.totalPaymentLimit).getD c.original.units) ∧
  p.x.file.facts.principal.term=.on c.terms.due

theorem one (c p) : valid c p=true ↔ Same c p := by simp [valid,Same,and_assoc]

def left (f : Flow) := f.price-(f.old+f.before)

def subsidiary (c : Cover) (p : Payment) := do
  let f ← ledger p p.x.file.relation.debt.units
  if valid c p then post c p.actual (left f) p.cut else none

theorem secondary (c p z) : subsidiary c p=some z ↔
    Same c p ∧ ∃ f,ledger p p.x.file.relation.debt.units=some f ∧
       Effective c p.actual (left f) p.cut z := by
  cases g : ledger p p.x.file.relation.debt.units <;>
    simp [subsidiary,←one,g,←used,bind,Option.bind] <;> split <;> simp [*]

theorem exactBalance {c p z} (h : subsidiary c p=some z) :
    consequence p=some (.security z.successor.units) ∧
    (∀ r,consequence p≠some (.recourse r)) ∧
    z.successor={p.x.file.relation.debt with creditor:=p.x.file.relation.additional,units:=z.successor.units} ∧ z.terms=c.terms ∧ z.date=p.actual.time ∧
    ∃ f,ledger p p.x.file.relation.debt.units=some f ∧
      z.successor.units=f.used ∧ z.held=f.external ∧ z.successor.units+f.extra=p.actual.what.units ∧
      z.held+z.successor.units+min f.price (f.old+f.before)=p.x.file.relation.debt.units := by
  obtain ⟨⟨_,s,b,j,_⟩,f,g,k⟩ := (secondary ..).mp h
  obtain ⟨x,t,y,q,w,_⟩ := intact ((used ..).mpr k)
  obtain ⟨_,a,m,v,_⟩ := balanced g
  have r : z.successor.units=f.used := by
    have u := congrArg Bond.units x
    obtain ⟨_,_,o,_,_,rfl⟩ := (closed ..).mp g
    exact u
  have price : f.price=p.x.file.relation.debt.units := by
    obtain ⟨_,_,o,_,_,rfl⟩ := (closed ..).mp g
    rfl
  have fpos : f.used≠0 := Nat.ne_of_gt (r ▸ t)
  refine ⟨?_,security s,?_,q,w,f,g,r,?_,by omega,?_⟩
  · simp [consequence,g,normal,s,Secondary.Warning.defaultRoute,fpos,r]
  · rw [b,j,r]
    obtain ⟨_,_,o,_,_,rfl⟩ := (closed ..).mp g
    exact x
  · unfold left at y;omega
  · unfold left at y;omega




structure Joint where
  birth : Moment
  previous : List Money
  actual : Money
  cut : Moment
  payable : Dogma.Evidence
  complete : Dogma.Evidence

def trace (c : Cover) (a : Joint) :=
  c.i.route==.solidary && a.payable==.yes && a.complete==.yes &&
  a.birth.through c.terms.due && Trace.ordered a.previous &&
  Many.distinct (a.actual.uid::a.previous.map Item.uid) &&
  a.previous.all (fun e => a.birth.through e.time && e.time.earlier a.actual.time && c.original.direct e)

def Recorded (c : Cover) (a : Joint) :=
  c.i.route=.solidary ∧ a.payable=.yes ∧ a.complete=.yes ∧
  a.birth.through c.terms.due=true ∧ Trace.Admissible a.previous ∧
  Many.Distinct (a.actual.uid::a.previous.map Item.uid) ∧
  ∀ e∈a.previous,a.birth.through e.time=true ∧ e.time.earlier a.actual.time=true ∧ Qualifies c.original e

theorem journal (c a) : trace c a=true ↔ Recorded c a := by
  simp [trace,Recorded,Trace.ordered_iff,Many.distinct_iff,List.all_eq_true,direct_iff,and_assoc]

def joint (c : Cover) (a : Joint) :=
  if trace c a then post c a.actual (c.original.units-volume c.original a.actual.time a.previous) a.cut
  else none

theorem solidary (c a z) : joint c a=some z ↔
    Recorded c a ∧ ∃ n,Received c.original a.actual.time a.previous n ∧
      Effective c a.actual (c.original.units-n) a.cut z := by
  cases h : trace c a <;> simp [joint,h,←journal,←received_iff,used]

end Dogma.Personal.Transfer.SuretyOutcome
