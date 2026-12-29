import Dogma.CounterLoss
import Dogma.Performance


set_option autoImplicit false
namespace Dogma.Redress
inductive Breach where | none | defective | missing | forbidden deriving DecidableEq, Repr
structure Incident where
  debt : Bond
  event : Moment
  kind : Breach
  deriving DecidableEq, Repr
structure Loss where
  id : Key
  deal : Deal
  obligation : Key
  victim : Person
  responsibleFor : Person
  atTime : Moment
  linked : Bool
  currency : Key
  units : Nat
  deriving DecidableEq, Repr

def relevant (i : Incident) (t : Moment) (x : Loss) :=
  let b := i.debt
  i.kind != Breach.none && i.event.through x.atTime && x.atTime.through t &&
    x.deal==b.deal && x.obligation==b.key && x.victim==b.creditor &&
    x.responsibleFor==b.debtor && x.linked && decide (0<x.units)
def Interest (i : Incident) (t : Moment) (x : Loss) :=
  i.kind≠.none ∧ x.atTime.inside i.event t=true ∧ x.deal=i.debt.deal ∧
    x.obligation=i.debt.key ∧ x.victim=i.debt.creditor ∧ x.responsibleFor=i.debt.debtor ∧
    x.linked=true ∧ 0<x.units
theorem relevant_iff (i t x) : relevant i t x=true ↔ Interest i t x := by
  simp [relevant,Interest,Moment.inside,Bool.and_eq_true,and_assoc]

def newDuty (i : Incident) (x : Loss) : Bond :=
  ⟨x.id,x.deal,i.debt.key,.derived i.debt.key,i.debt.debtor,i.debt.creditor,
    .doAct,.money x.currency,x.units⟩
def consequence (i : Incident) (t : Moment) (x : Loss) (basis : Bool) : Option Bond :=
  if relevant i t x && basis && x.id != i.debt.key then some (newDuty i x) else none
theorem cause (i t x basis b) :
    consequence i t x basis=some b ↔ Interest i t x ∧ basis=true ∧
    x.id≠i.debt.key ∧ newDuty i x=b := by
  simp [consequence,relevant_iff,Bool.and_eq_true,and_assoc]
theorem separate (i t x basis b) (h : consequence i t x basis=some b) :
    b≠i.debt ∧ b.source=i.debt.key ∧ b.debtor=i.debt.debtor ∧ b.creditor=i.debt.creditor := by
  obtain ⟨_,_,n,rfl⟩ := (cause ..).mp h
  exact ⟨fun e => n (congrArg Bond.key e),rfl,rfl,rfl⟩

def assess (i t x) (basis : Evidence) :=
  Evidence.conclude basis.options fun k => (consequence i t x k).isSome

theorem possible (i t x basis) :
    (assess i t x basis).allows true=true ↔
      basis.allows true=true ∧ Interest i t x ∧ x.id≠i.debt.key := by
  simp only [assess,Evidence.conclude_iff,Evidence.option_iff]
  constructor
  · rintro ⟨k,h,q⟩
    cases e : consequence i t x k with
    | none => simp [e] at q
    | some b =>
      obtain ⟨a,rfl,r,_⟩ := (cause ..).mp e
      exact ⟨h,a,r⟩
  · rintro ⟨h,z,k⟩
    have p := (cause i t x true (newDuty i x)).mpr ⟨z,rfl,k,rfl⟩
    exact ⟨true,h,by rw [p];rfl⟩

def demand (i : Incident) (t : Moment) (x : Loss) (basis : Bool) (xs : List (Item Delivery)) : Option Nat := do
  let b ← consequence i t x basis
  if Trace.ordered xs then some (b.units-volume b t (xs.filter fun e => x.atTime.through e.time)) else none
theorem demand_iff (i t x p xs n) :
    demand i t x p xs=some n ↔ ∃ b, consequence i t x p=some b ∧
      Trace.Admissible xs ∧ ∃ k, Received b t (xs.filter fun e => x.atTime.through e.time) k ∧ b.units-k=n := by
  simp [demand,bind,Option.bind_eq_some,Trace.ordered_iff,← received_iff]

def fromExchange (a : Exchange.Case) (h : Exchange.Harm) (t : Moment) :=
  (Incident.mk a.p.first t .missing,Loss.mk h.id h.deal h.breach h.victim
    h.wrongdoer t true 1 h.amount)
theorem sameLoss (a : Exchange.Case) (h : Exchange.Harm) (t : Moment) (n : Nat)
    (ok : Exchange.Linked a.p) (other : h.id≠a.p.second.key) (pos : 0<n) :
    Exchange.general a h=n ↔
      let (i,x) := fromExchange a h t
      ∃ b, consequence i t x h.generalTests=some b ∧ h.received+n=b.units := by
  rw [Exchange.general_iff _ _ _ pos]
  by_cases fresh : h.id = a.p.first.key <;>
    simp [ok,fromExchange,cause,Interest,newDuty,Moment.inside,Moment.through_iff,other,and_assoc,fresh] <;> omega

def timedLoss (a : Exchange.Case) (h : Exchange.Harm) :=
  (Incident.mk a.p.first h.missed .missing,Loss.mk h.id h.deal h.breach h.victim
    h.wrongdoer h.lossAt true 1 h.amount)

theorem onRecord (a : Exchange.Case) (h : Exchange.Harm) (t : Moment) (n : Nat)
    (u : Exchange.Attachment) (v : Exchange.Choice) (risk : Bool)
    (ok : Exchange.Linked a.p) (other : h.id≠a.p.second.key) (pos : 0<n) :
    Exchange.once u a v t risk h = n ↔
      let (i,x) := timedLoss a h
      Exchange.timeTest a h t=true ∧
      ∃ b, consequence i t x h.generalTests=some b ∧ (Exchange.measured h t).received+n=b.units := by
  rw [Exchange.assessed _ _ _ _ _ _ _ pos]
  dsimp only [timedLoss]
  apply and_congr_right
  intro d
  obtain ⟨_,e,f,_⟩ := (Exchange.time_iff ..).mp d
  rw [Exchange.general_iff _ _ _ pos]
  by_cases fresh : h.id = a.p.first.key <;>
    simp [ok,Exchange.measured,cause,Interest,newDuty,Moment.inside,e,f,other,and_assoc,fresh] <;> omega

namespace Cases
def part : Bond := ⟨7,4,6,.agreement,2,3,.doAct,.thing 1,1⟩
def incident : Incident := ⟨part,⟨5,1⟩,.missing⟩
def loss : Loss := ⟨8,4,7,3,2,⟨5,2⟩,true,1,7⟩
def t := Moment.mk 6 0
def payment (k n : Nat) : Item Delivery := ⟨1,4,⟨5,3⟩,⟨k,2,3,.money 1,n⟩⟩
theorem neighbor :
    assess incident t loss .yes=.yes ∧ assess incident t {loss with victim:=5} .yes=.no ∧
    assess incident t loss .unknown=.unknown ∧ assess incident t loss .no=.no ∧
    assess incident t loss .conflict=.conflict ∧
    assess incident t {loss with linked:=false} .yes=.no ∧
    assess incident ⟨5,1⟩ loss .yes=.no ∧
    demand incident t loss true []=some 7 ∧ demand incident t loss true [payment 8 5]=some 2 ∧
    demand incident t loss true [payment 7 5]=some 7 ∧
    demand incident t loss true [{payment 8 5 with time:=⟨5,1⟩}]=some 7 ∧
    demand incident t loss true [payment 8 5,payment 8 5]=none ∧
    volume part t [payment 8 7]=0 ∧ demand incident t loss true [payment 8 7]=some 0 := by
  repeat' first | apply And.intro | rfl
end Cases
end Dogma.Redress
