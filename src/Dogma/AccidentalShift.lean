import Dogma.GainMoved
import Dogma.GainAllocation
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Dogma.Gain.Accident
open Author



structure Stock where
  first : Person
  second : Person
  place : Nat
  material : Material
  lot : Key
  deriving Repr, DecidableEq

structure Count where
  stock : Stock
  amount : Holdings
  deriving Repr, DecidableEq

inductive Cause where
  | wandering | flood | intendedPayment
  deriving Repr, DecidableEq

def origin : Material → Cause
  | .animals => .wandering
  | .timber => .flood

structure Contact where
  stock : Stock
  cause : Cause
  deriving Repr, DecidableEq

structure Mix where
  start : Item Count
  contact : Item Contact
  finish : Item Count
  fromEvent : Key
  attributed : Evidence
  deriving Repr, DecidableEq

structure Shift where
  event : Key
  deal : Deal
  time : Moment
  causeId : Key
  thoughtDue : Option Key
  cause : Cause
  fromOwner : Person
  beneficiary : Person
  asset : Object
  amount : Nat
  deriving Repr, DecidableEq

def matched (m : Mix) (t : Moment) :=
  let a:=m.start
  let e:=m.contact
  let b:=m.finish
  let s:=e.what.stock
  a.uid != e.uid && a.uid != b.uid && e.uid != b.uid && e.uid == m.fromEvent &&
    a.deal == e.deal && e.deal == b.deal && a.what.stock == s && b.what.stock == s &&
    s.first != s.second && e.what.cause == origin s.material && m.attributed == .yes &&
    a.time.earlier e.time && e.time.earlier b.time && b.time.through t

def Linked (m : Mix) (t : Moment) :=
  let a:=m.start
  let e:=m.contact
  let b:=m.finish
  let s:=e.what.stock
  a.uid ≠ e.uid ∧ a.uid ≠ b.uid ∧ e.uid ≠ b.uid ∧ e.uid=m.fromEvent ∧
    a.deal=e.deal ∧ e.deal=b.deal ∧ a.what.stock=s ∧ b.what.stock=s ∧
    s.first ≠ s.second ∧ e.what.cause=origin s.material ∧ m.attributed=.yes ∧
    a.time.earlier e.time=true ∧ e.time.earlier b.time=true ∧ b.time.through t=true

theorem matched_iff (m t) : matched m t=true ↔ Linked m t := by
  simp [matched,Linked,and_assoc]

def find (a b : Holdings) : Option (Side × Nat) :=
  if a.left+a.right=b.left+b.right then
    if a.left<b.left then some (.left,b.left-a.left)
    else if a.right<b.right then some (.right,b.right-a.right)
    else none
  else none

theorem find_iff (k a b s n) :
    find a b=some (s,n) ↔ consistent k a b s n := by
  rw [movement]
  cases s <;> unfold find <;> (repeat' first | split | simp | omega)

def distribute (m : Mix) (s : Side) (n : Nat) : Shift :=
  let w:=m.contact.what.stock
  ⟨m.finish.uid,m.finish.deal,m.finish.time,m.contact.uid,none,m.contact.what.cause,
    if s=.left then w.second else w.first,
    if s=.left then w.first else w.second,.thing w.lot,n⟩

def mix (m : Mix) (t : Moment) : Option Shift :=
  if matched m t then
    (find m.start.what.amount m.finish.what.amount).map fun x => distribute m x.1 x.2
  else none

def Redistributed (m : Mix) (t : Moment) (z : Shift) :=
  Linked m t ∧ ∃ s n, consistent m.contact.what.stock.material m.start.what.amount
    m.finish.what.amount s n ∧ z=distribute m s n

theorem mix_iff (m t z) : mix m t=some z ↔ Redistributed m t z := by
  simp only [mix,Redistributed,← matched_iff,← find_iff]
  split
  · rename_i h
    simp only [h,true_and,Option.map_eq_some']
    constructor
    · rintro ⟨⟨s,n⟩,k,rfl⟩;exact ⟨s,n,k,rfl⟩
    · rintro ⟨s,n,k,rfl⟩;exact ⟨(s,n),k,rfl⟩
  · rename_i h; simp [h]

theorem existsMix (m : Mix) (t : Moment) :
    (∃ z, mix m t=some z) ↔ Linked m t ∧
      Conserves m.start.what.amount m.finish.what.amount ∧
      m.start.what.amount≠m.finish.what.amount := by
  rw [← change m.contact.what.stock.material]
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨l,s,n,k,_⟩ := (mix_iff ..).mp h
    exact ⟨l,s,n,k⟩
  · rintro ⟨l,s,n,k⟩
    exact ⟨_,(mix_iff ..).mpr ⟨l,s,n,k,rfl⟩⟩

theorem parties (m : Mix) (t z) (h : mix m t=some z) :
    z.fromOwner≠z.beneficiary ∧ 0<z.amount ∧ z.time.through t=true ∧
    z.cause=origin m.contact.what.stock.material := by
  obtain ⟨l,s,n,k,rfl⟩ := (mix_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,ne,g,_,_,_,a⟩ := l
  have p := ((movement ..).mp k).1
  cases s
  · exact ⟨Ne.symm ne,p,a,g⟩
  · exact ⟨ne,p,a,g⟩

end Dogma.Gain.Accident
