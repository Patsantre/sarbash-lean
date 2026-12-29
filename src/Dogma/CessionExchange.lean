import Dogma.Refund
import Dogma.Conveyance
set_option autoImplicit false
namespace Dogma.Cession.Exchange



inductive Intention where
  | gift
  | sale (currency amount : Nat) (due : Moment)
  | barter (thing amount : Nat) (due : Moment)
  deriving Repr, DecidableEq
structure File where
  right : Right
  m : Move
  contract : Deal
  priceKey : Key
  consent : Bargain
  offer : Intention
  assent : Option Intention
  deriving Repr, DecidableEq

def formal (x : File) (t : Moment) :=
  inspect x.right x.m t == .pass &&
  signed x.m x.consent && x.consent.quantity == x.right.b.units &&
  x.assent == some x.offer && x.contract != x.m.deal && x.priceKey != x.m.key

def Formed (x : File) (t : Moment) :=
  x.m.date.through t=true ∧ Matches x.right x.m ∧ 0<x.right.b.units ∧
  x.right.char=.ordinary ∧ x.consent.fromParty=x.m.old ∧ x.consent.toParty=x.m.next ∧
  x.consent.willGive=true ∧ x.consent.willTake=true ∧ x.consent.quantity=x.right.b.units ∧
  x.assent=some x.offer ∧ x.contract≠x.m.deal ∧ x.priceKey≠x.m.key

theorem formed_iff (x t) : formal x t=true ↔ Formed x t := by
  simp [formal,Formed,pass_iff,signed,and_assoc]


def proposal (x : File) := Event.mk x.m (.agreement x.consent) (some x.m.date)
theorem proposal_full (x t) (h : Formed x t) :
    change x.right (proposal x) t true=some (splitAt x.right x.m x.right.b.units) := by
  obtain ⟨a,b,c,d,e,f,g,i,j,_⟩ := h
  have m := (pass_iff ..).mpr ⟨a,b,c,d⟩
  have le : x.m.date.through x.m.date=true := by simp [Moment.through_iff]
  simp [change,proposal,certain,Option.any,a,le,m,dueTo,signed,e,f,g,i,j,count,c]

structure Term where
  bond : Bond
  due : Moment
  deriving DecidableEq, Repr

def obligation (x : File) (o : Object) (n : Nat) (d : Moment) : Term :=
  ⟨⟨x.priceKey,x.contract,x.m.id,.agreement,x.m.next,x.m.old,.doAct,o,n⟩,d⟩

def term (x : File) : Option Term := match x.offer with
  | .gift => none
  | .sale k n d => some (obligation x (.money k) n d)
  | .barter k n d => some (obligation x (.thing k) n d)

theorem gift_iff (x) : term x=none ↔ x.offer=.gift := by cases h : x.offer <;> simp [term,h]
theorem price_iff (x z) : term x=some z ↔
    (∃ k n d, x.offer=.sale k n d ∧ z=obligation x (.money k) n d) ∨
    (∃ k n d, x.offer=.barter k n d ∧ z=obligation x (.thing k) n d) := by
  cases h : x.offer <;> simp [term,h,and_assoc] <;> exact eq_comm

theorem reversed (x z) (h : term x=some z) :
    z.bond.debtor=x.m.next ∧ z.bond.creditor=x.m.old ∧
    z.bond.deal=x.contract ∧ z.bond.key=x.priceKey ∧ z.bond.source=x.m.id := by
  rcases (price_iff ..).mp h with ⟨k,n,d,_,rfl⟩ | ⟨k,n,d,_,rfl⟩ <;>
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

structure Price where
  obligation : Term
  paid : Nat
  left : Nat
  matured : Nat
  deriving DecidableEq, Repr

abbrev Entries := List (Item Delivery)

def entries (x : File) (z : Term) (t : Moment) (ps : Entries) :=
  decide (0 < z.bond.units) && x.m.date.through z.due &&
  Trace.ordered ps && ps.all (fun p => p.uid != x.m.id && x.m.date.through p.time && p.time.through t &&
    z.bond.direct p) && decide (volume z.bond t ps ≤ z.bond.units)
theorem entries_iff (x z t ps) : entries x z t ps=true ↔
    0<z.bond.units ∧ x.m.date.through z.due=true ∧ Trace.Admissible ps ∧
    (∀ p ∈ ps, p.uid≠x.m.id ∧ x.m.date.through p.time=true ∧ p.time.through t=true ∧ Qualifies z.bond p) ∧
    volume z.bond t ps ≤ z.bond.units := by
  simp [entries,Trace.ordered_iff,List.all_eq_true,direct_iff,and_assoc]

def statement (z : Term) (t : Moment) (ps : Entries) : Price :=
  let n := volume z.bond t ps
  let l := z.bond.units-n
  ⟨z,n,l,if z.due.through t then l else 0⟩

def valid (x : File) (t : Moment) (ps : Entries) := formal x t &&
    match term x with | none => ps.isEmpty | some z => entries x z t ps

def bill (x : File) (t : Moment) (ps : Entries) := (term x).map fun z => statement z t ps

theorem balance (x t ps y) (a : valid x t ps=true) (h : bill x t ps=some y) :
    Formed x t ∧ term x=some y.obligation ∧ Received y.obligation.bond t ps y.paid ∧
    y.paid+y.left=y.obligation.bond.units ∧
    y.matured=(if y.obligation.due.through t then y.left else 0) := by
  obtain ⟨z,c,rfl⟩ := Option.map_eq_some.mp h
  simp only [valid,c,Bool.and_eq_true,formed_iff,entries_iff] at a
  have le := a.2.2.2.2.2
  exact ⟨a.1,c,(received_iff _ _ _ _).mp rfl,Nat.add_sub_of_le le,rfl⟩
end Dogma.Cession.Exchange
