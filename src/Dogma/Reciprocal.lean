import Dogma.Bilateral
import Dogma.DepositExit
import Dogma.DemandTime



set_option autoImplicit false
namespace Dogma.Exchange

structure Pair where
  first : Bond
  second : Bond
  interlocked : Bool
  deriving Repr, DecidableEq

def Pair.links (p : Pair) : List Bilateral.Link := [⟨p.first,.main⟩,⟨p.second,.main⟩]

def pair (p : Pair) :=
  p.first.key != p.second.key && p.first.deal == p.second.deal &&
    p.first.debtor != p.first.creditor && p.first.debtor == p.second.creditor &&
    p.first.creditor == p.second.debtor && p.interlocked

def Linked (p : Pair) :=
  p.first.key ≠ p.second.key ∧ p.first.deal = p.second.deal ∧
    p.first.debtor ≠ p.first.creditor ∧ p.first.debtor = p.second.creditor ∧
    p.first.creditor = p.second.debtor ∧ p.interlocked = true

theorem pair_iff (p : Pair) : pair p = true ↔ Linked p := by simp [pair,Linked,and_assoc]

theorem main_links (p : Pair) (h : Linked p) :
    Bilateral.exchange p.first.deal p.first.debtor p.first.creditor p.links p.interlocked = true := by
  obtain ⟨_,d,n,a,b,e⟩ := h
  apply (Bilateral.exchange_iff _ _ _ _ _).mpr
  exact ⟨n,⟨⟨p.first,.main⟩,by simp [Pair.links],rfl,rfl,rfl,Or.inl rfl⟩,
    ⟨⟨p.second,.main⟩,by simp [Pair.links],d.symm,b.symm,a.symm,Or.inl rfl⟩,e⟩

theorem changed_type (p : Pair) : pair {p with interlocked:=false} = false := by simp [pair]

def afterFull (p : Pair) (xs : List (Item Delivery)) (t : Moment) :=
  pair p && Trace.ordered xs && decide (0 < p.first.units) &&
    decide (p.first.units ≤ volume p.first t xs)

theorem after_iff (p : Pair) (xs : List (Item Delivery)) (t : Moment) :
    afterFull p xs t = true ↔ Linked p ∧ Trace.Admissible xs ∧ 0 < p.first.units ∧
      ∃ n, Received p.first t xs n ∧ p.first.units ≤ n := by
  simp [afterFull,pair_iff,Trace.ordered_iff,← received_iff,and_assoc]

structure Tariff where
  pairing : Pair
  unitCost : Nat
  begins : Moment
  closes : Moment
  deriving Repr, DecidableEq

def month (a : Tariff) (xs : List (Item Delivery)) :=
  xs.filter fun x => x.time.inside a.begins a.closes

def invoice (a : Tariff) (xs : List (Item Delivery)) (t : Moment) :=
  if pair a.pairing && Trace.ordered xs && a.begins.through a.closes && a.closes.earlier t then
    some { a.pairing.second with units:=volume a.pairing.first a.closes (month a xs) * a.unitCost }
  else none

theorem tariff_iff (a : Tariff) (xs : List (Item Delivery)) (t : Moment) (b : Bond) :
    invoice a xs t = some b ↔ Linked a.pairing ∧ Trace.Admissible xs ∧
      a.begins.through a.closes = true ∧ a.closes.earlier t = true ∧
      ∃ n, Received a.pairing.first a.closes (month a xs) n ∧
        {a.pairing.second with units:=n * a.unitCost} = b := by
  simp only [invoice,Bool.and_eq_true,← pair_iff,← Trace.ordered_iff,← received_iff]
  split <;> simp_all [and_assoc]

def onDemand (b : Bond) (clock : DemandTime.Clock) (terms : DemandTime.Terms)
    (cut : Moment) (calls : List (Item DemandTime.Call)) :=
  (DemandTime.deadlines b clock terms cut calls).any (fun d => decide (d < cut.day))

theorem due_iff (b : Bond) (clock : DemandTime.Clock) (terms : DemandTime.Terms)
    (cut : Moment) (calls : List (Item DemandTime.Call)) :
    onDemand b clock terms cut calls = true ↔
      ∃ m, DemandTime.Begun b clock terms cut calls m ∧ m.day + DemandTime.grace terms < cut.day := by
  simp only [onDemand,List.any_eq_true,DemandTime.deadlines_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨n,⟨m,g,rfl⟩,u⟩; exact ⟨m,g,u⟩
  · rintro ⟨m,g,u⟩; exact ⟨_,⟨m,g,rfl⟩,u⟩

def goods (n : Nat) : Bond := ⟨7,7,1,.agreement,0,1,.doAct,.thing 9,n⟩
def price (n : Nat) : Bond := ⟨8,7,1,.agreement,1,0,.doAct,.money 1,n⟩
def advance (n rate : Nat) : Pair := ⟨price (n*rate),goods n,true⟩
def postpay (n rate : Nat) : Pair := ⟨goods n,price (n*rate),true⟩
def sent (b : Bond) (n id : Nat) (t : Moment) : Item Delivery :=
  ⟨id,b.deal,t,⟨b.key,b.debtor,b.creditor,b.object,n⟩⟩

def call : Item DemandTime.Call := ⟨11,7,⟨1,1⟩,⟨8,0,1,some ⟨3,1⟩⟩⟩
def wire := sent (price 40) 40 1 ⟨3,2⟩
def service := {goods 1 with object:=.service 19}
def dataPlan : Tariff := ⟨⟨service,price 0,true⟩,3,⟨1,0⟩,⟨30,9⟩⟩
def traffic := [sent service 2 1 ⟨0,2⟩,sent service 5 2 ⟨1,1⟩,sent service 2 3 ⟨30,9⟩,
  sent service 4 4 ⟨31,0⟩]

theorem sales :
    pair (advance 4 10) = true ∧ pair {advance 4 10 with first:={price 40 with deal:=8}} = false ∧
    afterFull (advance 4 10) [wire] ⟨3,1⟩ = false ∧ afterFull (advance 4 10) [wire] ⟨3,2⟩ = true ∧
    afterFull (advance 4 10) [sent (price 40) 39 1 ⟨3,2⟩] ⟨3,2⟩ = false ∧
    afterFull (advance 4 10) [{wire with what:={wire.what with forKey:=88}}] ⟨3,2⟩ = false ∧
    invoice dataPlan traffic ⟨30,9⟩ = none ∧ invoice dataPlan traffic ⟨31,0⟩ = some (price 21) ∧
    invoice dataPlan [] ⟨31,0⟩ = some (price 0) := by decide

theorem clock :
    onDemand (price 40) .receipt DemandTime.blank ⟨10,0⟩ [call] = false ∧
    onDemand (price 40) .receipt DemandTime.blank ⟨11,0⟩ [call] = true ∧
    onDemand (price 40) .presentation DemandTime.blank ⟨9,0⟩ [call] = true ∧
    onDemand (price 40) .receipt DemandTime.blank ⟨11,0⟩ [] = false ∧
    onDemand (price 40) .receipt DemandTime.blank ⟨11,0⟩ [{call with deal:=8}] = false := by decide

end Dogma.Exchange
