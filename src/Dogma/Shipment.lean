import Dogma.CreditorIdentity



set_option autoImplicit false
namespace Dogma.Redress.Cooperate.Shipment
open DefaultTime

structure Inventory where
  owner : Person
  forDebt : Key
  goods : Key
  packed : Nat
  vehicle : Nat
  deriving Repr, DecidableEq

structure Direction where
  buyer : Person
  supplier : Person
  forDebt : Key
  address : Key
  deriving Repr, DecidableEq

structure Inquiry where
  b : Bond
  goods : Key
  agreed : Moment
  limit : Moment
  source : DemandTime.Source
  known : List Key
  alternative : Option Key
  stock : Item Inventory
  letters : List (Item Direction)
  completeThrough : Option Moment
  deriving Repr, DecidableEq

def present (x : Inquiry) :=
  x.letters.filter fun e => e.time.through x.stock.time

def relevant (x : Inquiry) (e : Item Direction) :=
  e.deal==x.b.deal && e.what.buyer==x.b.creditor && e.what.supplier==x.b.debtor &&
    e.what.forDebt==x.b.key && decide (e.what.address ∈ x.known) &&
    x.agreed.through e.time

def destination (x : Inquiry) :=
  x.alternative.any (fun k => decide (k ∈ x.known)) || (present x).any (relevant x)

theorem whereTo (x) : destination x=true ↔
    (∃ k, x.alternative=some k ∧ k ∈ x.known) ∨
    ∃ e ∈ x.letters, e.time.through x.stock.time=true ∧ e.deal=x.b.deal ∧
      e.what.buyer=x.b.creditor ∧ e.what.supplier=x.b.debtor ∧ e.what.forDebt=x.b.key ∧
      e.what.address ∈ x.known ∧ x.agreed.through e.time=true := by
  cases e : x.alternative <;>
    simp [destination,present,relevant,List.any_eq_true,List.mem_filter,e,Option.any,and_assoc]

def checked (x : Inquiry) :=
  x.agreed.through x.limit && x.limit.earlier x.stock.time && x.b.conduct==.doAct &&
  x.b.object==.thing x.goods && x.b.creditor != x.b.debtor && decide (0<x.b.units) &&
  x.stock.what.owner==x.b.debtor && x.stock.deal==x.b.deal &&
  x.stock.what.forDebt==x.b.key && x.stock.what.goods==x.goods && (!x.known.isEmpty && x.alternative.all (fun k => decide (k ∈ x.known))) &&
  Trace.ordered (present x) && x.completeThrough.any (x.stock.time.through ·)

def enough (x : Inquiry) :=
  decide (x.b.units≤x.stock.what.packed) && decide (x.b.units≤x.stock.what.vehicle)

def possible (x : Inquiry) (supplied : Bool) := enough x && (destination x || supplied)

def obstacle (x : Inquiry) : Block :=
  ⟨x.b.key,x.b.deal,x.b.creditor,x.b.debtor,x.stock.time,none,.omission x.source true⟩

def facts (x : Inquiry) : Case :=
  ⟨x.b,[],x.stock.time,[],[obstacle x],possible x true,!destination x⟩

def assess (x : Inquiry) :=
  if checked x then some (ordinary true (facts x)) else none

def Ground (x : Inquiry) :=
  x.source=.terms ∨ x.source=.law ∨ x.source=.habit ∨ x.source=.nature

theorem depends (x) :
    assess x=some true ↔ checked x=true ∧ Ground x ∧
      possible x true=true ∧ possible x false=false := by
  have linked : (obstacle x).response=.omission x.source true := rfl
  have one : ordinary true (facts x)=current true (facts x) (obstacle x) := by
    simp [ordinary,facts]
  cases good : checked x with
  | false => simp [assess,good]
  | true =>
    have data := good
    simp only [checked,Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq] at data
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,ne⟩,pos⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := data
    have currentTime : x.stock.time.through x.stock.time=true := by simp [Moment.through_iff]
    have ready : Open (facts x) := by
      exact ⟨.nil,0,.start,pos⟩
    have actual : Current (facts x).claim (facts x).cut (obstacle x) :=
      ⟨rfl,rfl,rfl,rfl,ne,currentTime,by simp [obstacle]⟩
    simp only [assess,good,if_pos,Option.some.injEq,one,omission_iff _ _ _ _ linked,ready,actual]
    change (_ ∧ possible x true=true ∧ _ ∧ (!destination x)=true ∧ _ ∧ Ground x) ↔ _
    cases a : enough x <;> cases b : destination x <;> simp [possible,a,b,and_comm,Ground]

theorem prepared (x) :
    assess x=some true ↔ checked x=true ∧ Ground x ∧
      x.b.units≤x.stock.what.packed ∧ x.b.units≤x.stock.what.vehicle ∧ destination x=false := by
  rw [depends]
  by_cases p : x.b.units≤x.stock.what.packed <;>
    by_cases v : x.b.units≤x.stock.what.vehicle <;> simp [possible,enough,p,v]

theorem noRelief (x : Inquiry) (lack : x.stock.what.packed<x.b.units ∨
    x.stock.what.vehicle<x.b.units) (ok : checked x=true) :
    assess x=some false ∧ creditorLate (facts x)=false := by
  have h : enough x=false := by
    simp [enough]
    omega
  simp [assess,ok,ordinary,current,creditorLate,facts,possible,h]

theorem forDebtor (x : Inquiry) (p : assess x=some true) :
    creditorLate (facts x)=true ∧ rightToCompel (facts x) false=false := by
  have c := ((prepared ..).mp p).1
  have m : ordinary true (facts x)=true := by simpa [assess,c] using p
  exact ⟨(creditor_iff ..).mpr (Cooperate.ready _ _ m),by simp [rightToCompel]⟩

end Dogma.Redress.Cooperate.Shipment
