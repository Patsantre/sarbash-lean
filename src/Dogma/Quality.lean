import Dogma.Standard



set_option autoImplicit false
namespace Dogma.Quality
open Standard

structure Order where
  claim : Bond
  due : Moment
  atPlace : List Rule
  deriving DecidableEq, Repr

structure Event where
  act : Item Delivery
  place : Nat
  received : Bool
  deriving DecidableEq, Repr

structure Report where
  partiesObject : Bool
  quantity : Bool
  time : Bool
  place : Evidence
  receipt : Bool
  deriving DecidableEq, Repr

def inspect (v : Reading) (o : Order) (e : Event) : Report :=
  ⟨o.claim.direct e.act,e.act.what.units == o.claim.units,
   e.act.time.through o.due,response v o.atPlace e.place,e.received⟩

def Report.conforms (r : Report) :=
  r.partiesObject && r.quantity && r.time && r.place == .yes

def Report.finished (r : Report) := r.conforms && r.receipt

def Exact (v : Reading) (o : Order) (e : Event) :=
  Qualifies o.claim e.act ∧ e.act.what.units = o.claim.units ∧
  (e.act.time.day < o.due.day ∨ e.act.time.day = o.due.day ∧ e.act.time.pos ≤ o.due.pos) ∧
  Allowed v o.atPlace e.place

theorem conformity_iff (v : Reading) (o : Order) (e : Event) :
    (inspect v o e).conforms = true ↔ Exact v o e := by
  simp [inspect,Report.conforms,Exact,and_assoc,direct_iff,Moment.through_iff,correct_iff]

theorem complete_iff (v : Reading) (o : Order) (e : Event) :
    (inspect v o e).finished = true ↔ Exact v o e ∧ e.received = true := by
  rw [Report.finished,Bool.and_eq_true,conformity_iff]
  rfl



def count (o : Order) (e : Event) (cut : Moment) :=
  balance o.claim cut (if e.received then [e.act] else [])

theorem discharges (v : Reading) (o : Order) (e : Event)
    (h : (inspect v o e).finished = true) :
    (count o e o.due).openAmount = 0 := by
  rw [complete_iff] at h
  obtain ⟨⟨a,b,c,_⟩,f⟩ := h
  rw [← direct_iff] at a
  rw [← Moment.through_iff] at c
  simp [count,f,balance,volume,a,b,c,settle]

theorem receipt_independent (v : Reading) (o : Order) (e : Event) (r : Bool) :
    (inspect v o {e with received:=r}).conforms = (inspect v o e).conforms := rfl

def goods : Order :=
  ⟨⟨6,3,1,.agreement,10,20,.doAct,.thing 12,50⟩,⟨5,2⟩,[⟨.law,7⟩]⟩

def truck (position : Nat) (r : Bool) : Event :=
  ⟨⟨8,3,⟨5,position⟩,⟨6,10,20,.thing 12,50⟩⟩,7,r⟩

theorem delay :
    (inspect .alternative goods (truck 2 true)).finished = true ∧
    (inspect .alternative goods (truck 3 true)).time = false ∧
    (inspect .alternative goods (truck 3 true)).conforms = false ∧
    (count goods (truck 3 true) ⟨5,3⟩).openAmount = 0 ∧
    (count goods (truck 3 true) ⟨5,2⟩).openAmount = 50 ∧
    (count goods (truck 3 false) ⟨5,3⟩).openAmount = 50 ∧
    (inspect .alternative goods (truck 2 false)).finished = false := by decide



def inverse (x : Item Delivery) : Bond :=
  ⟨x.uid,x.deal,x.uid,.restitution,x.what.recipient,x.what.giver,
    .doAct,x.what.object,x.what.units⟩

def undo (x : Item Delivery) (xs : List (Item Delivery)) :=
  xs.any fun e => (inverse x).direct e && e.what.units == x.what.units &&
    x.time.earlier e.time && x.uid != e.uid

def Restored (x : Item Delivery) (xs : List (Item Delivery)) :=
  ∃ e ∈ xs, Qualifies (inverse x) e ∧ e.what.units = x.what.units ∧
    x.time.earlier e.time = true ∧ x.uid ≠ e.uid

theorem undo_iff (x : Item Delivery) (xs : List (Item Delivery)) :
    undo x xs = true ↔ Restored x xs := by
  simp [undo,Restored,List.any_eq_true,direct_iff,and_assoc]

def paired (x y : Item Delivery) (xs : List (Item Delivery)) :=
  x.deal == y.deal && x.what.giver == y.what.recipient &&
  x.what.recipient == y.what.giver && x.what.giver != x.what.recipient &&
  Trace.ordered (x::y::xs) && undo x xs && undo y xs

theorem both_iff (x y : Item Delivery) (xs : List (Item Delivery)) :
    paired x y xs = true ↔ x.deal = y.deal ∧ x.what.giver = y.what.recipient ∧
    x.what.recipient = y.what.giver ∧ x.what.giver ≠ x.what.recipient ∧
    Trace.Admissible (x::y::xs) ∧ Restored x xs ∧ Restored y xs := by
  simp [paired,and_assoc,Trace.ordered_iff,undo_iff]

def x1 : Item Delivery := (truck 2 true).act
def x2 : Item Delivery := ⟨9,3,⟨5,4⟩,⟨7,20,10,.money 1,15⟩⟩
def y1 : Item Delivery := ⟨12,3,⟨6,1⟩,⟨8,20,10,.thing 12,50⟩⟩
def y2 : Item Delivery := ⟨13,3,⟨6,2⟩,⟨9,10,20,.money 1,15⟩⟩
theorem two_returns :
    paired x1 x2 [y1,y2] = true ∧ paired x1 x2 [y2] = false ∧
    paired x1 x2 [y1,y1,y2] = false := by decide


structure Vote where
  member : Person
  agenda : Key
  yes : Bool
  deriving DecidableEq, Repr

def cast (deal : Deal) (agreed : Vote) (actual : Item Vote) :=
  actual.deal == deal && actual.what == agreed

theorem vote_iff (deal : Deal) (agreed : Vote) (e : Item Vote) :
    cast deal agreed e = true ↔ e.deal = deal ∧ e.what.member = agreed.member ∧
    e.what.agenda = agreed.agenda ∧ e.what.yes = agreed.yes := by
  cases agreed; cases e with
  | mk id d t v => cases v; simp [cast,and_assoc]

theorem member :
    cast 3 ⟨10,4,true⟩ ⟨1,3,⟨1,1⟩,⟨10,4,true⟩⟩ = true ∧
    cast 3 ⟨10,4,true⟩ ⟨1,3,⟨1,1⟩,⟨10,4,false⟩⟩ = false := by decide
end Dogma.Quality
