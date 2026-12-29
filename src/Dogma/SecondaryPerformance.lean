import Dogma.SecondaryTriangle
import Dogma.Distinct



set_option autoImplicit false
namespace Dogma.Secondary.Triangle
open Means.Instant
open Offset
abbrev Money := Item Delivery
structure Payment where
  x : Claim
  before : List Money
  actual : Money
  cut : Moment
  complete : Dogma.Evidence

def process (x : Claim) (suit : Option (Key × Moment) := none) : Warning.Process :=
  ⟨x.file.relation,x.demand.uid,x.demand.time,x.demand.what.amount,suit⟩

def oldIds (x : Claim) :=
  let f := x.file
  x.demand.uid::f.history.request.uid::(EventKeys.opt f.history.answer ++
    f.entries.map Item.uid ++ f.entries.filterMap fun y =>
      match y.what with | .delivery j _ => some j | _ => none)

def newIds (p : Payment) := p.actual.uid::p.before.map Item.uid
def paidToCreditor (p : Payment) :=
  {p.x.file.relation.debt with debtor:=p.x.file.relation.additional} |>.direct p.actual

def admissible (p : Payment) :=
  let x := p.x
  let t := x.demand.time
  let y := x.file
  p.complete==.yes && Warning.supported (process x) p.cut p.actual &&
    y.entries.all (fun e => e.time.earlier t) &&
    y.history.answer.all (fun a => a.time.earlier t && a.what.received.all (fun u => u.earlier t)) &&
    Trace.ordered p.before && p.before.all (fun e =>
      t.earlier e.time && e.time.earlier p.actual.time && y.relation.debt.direct e) &&
    Many.distinct (newIds p) &&
    (newIds p).all (fun i => decide (i∉oldIds x) && (y.papers i).isNone)

def Proper (p : Payment) :=
  let x := p.x
  let t := x.demand.time
  let y := x.file
  p.complete=.yes ∧ Warning.supported (process x) p.cut p.actual=true ∧
    (∀ e∈y.entries,e.time.earlier t=true) ∧
    (∀ a,y.history.answer=some a → a.time.earlier t=true ∧
      ∀ u,a.what.received=some u → u.earlier t=true) ∧
    Trace.Admissible p.before ∧ (∀ e∈p.before,
      t.earlier e.time=true ∧ e.time.earlier p.actual.time=true ∧ Qualifies y.relation.debt e) ∧
    Many.Distinct (newIds p) ∧ (∀ i∈newIds p,i∉oldIds x ∧ y.papers i=none)

theorem paid (p) : admissible p=true ↔ Proper p := by
  have q (a : Option Secondary.Answer) (t : Moment) :
      a.all (fun e => e.time.earlier t && e.what.received.all (fun u => u.earlier t))=true ↔
      ∀ e,a=some e → e.time.earlier t=true ∧ ∀ u,e.what.received=some u → u.earlier t=true := by
    cases a with
    | none => simp [Option.all]
    | some e => cases j : e.what.received <;> simp [j,Option.all]
  have absent (a : Option (Item Statement)) : a.isNone=true ↔ a=none := by
    cases a <;> simp
  simp [admissible,Proper,q,absent,Many.distinct_iff,Trace.ordered_iff,direct_iff,
    List.all_eq_true,and_assoc]

def initial (p : Payment) (r : Result) :=
  p.x.file.relation.debt.units-r.booked.principalLeft
def further (p : Payment) :=
  volume p.x.file.relation.debt p.actual.time p.before


def previously (p : Payment) (r : Result) := initial p r + further p

structure Flow where
  price : Nat
  old : Nat
  before : Nat
  paid : Nat
  used : Nat
  external : Nat
  extra : Nat
  deriving Repr, DecidableEq

def compute (p : Payment) (r : Result) (price : Nat) : Flow :=
  let left := price-previously p r
  let n := min left p.actual.what.units
  ⟨price,initial p r,further p,p.actual.what.units,n,left-n,p.actual.what.units-n⟩

def ledger (p : Payment) (price : Nat) : Option Flow := do
  let r ← hearClaim p.x
  if admissible p && r.booked.principalLeft==p.x.demand.what.amount &&
    decide (price≤p.x.file.relation.debt.units) then some (compute p r price) else none

theorem closed (p price f) : ledger p price=some f ↔
    Proper p ∧ price≤p.x.file.relation.debt.units ∧
    ∃ r, Reviewed p.x r ∧ r.booked.principalLeft=p.x.demand.what.amount ∧ f=compute p r price := by
  cases k : hearClaim p.x with
  | none => simp [ledger,k,←hearing]
  | some r =>
    simp [ledger,k,←hearing,←paid,bind,Option.bind,and_assoc]
    intro _
    exact ⟨fun ⟨b,g,e⟩ => ⟨g,b,e.symm⟩,fun ⟨g,b,e⟩ => ⟨b,g,e.symm⟩⟩

theorem balanced {p price f} (h : ledger p price=some f) :
    paidToCreditor p=true ∧ f.paid=p.actual.what.units ∧ f.paid=f.used+f.extra ∧
    min f.price (f.old+f.before) + f.used + f.external=f.price ∧
    (f.external=0 ∨ f.extra=0) ∧
    f.used≤p.x.demand.what.amount ∧ f.used≤p.x.file.relation.bound ∧
    (∃ r,hearClaim p.x=some r ∧
      f.old=(Presentation.Prefix.opening p.x.file).credited+r.booked.cash+r.booked.net) := by
  obtain ⟨u,k,r,l,j,rfl⟩ := (closed ..).mp h
  have e := (hearing ..).mpr l
  obtain ⟨_,_,b,g,_⟩ := bound e
  have q := (Warning.paid_iff ..).mp u.2.1
  have m : paidToCreditor p=true := (direct_iff ..).mpr q.2.2.1
  refine ⟨m,rfl,?_,?_,?_,?_,?_,r,e,?_⟩ <;>
    simp only [compute,previously,initial] <;> omega
end Dogma.Secondary.Triangle
