import Dogma.PeriodicPayment



set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
namespace Dogma.Maintenance.Periods
open Venue Venue.Bank

def snapshot (v : Point) (day growth directed n cost : Nat) (r := false) :=
  (cut v day growth directed n cost r).map fun z =>
    (z.next.first.capital,z.next.second.costs,z.next.second.capital,z.pending)

def schedule (s : Periods) : List Destination.Entry :=
  let b := bankCase.claim
  [⟨{b with key:=81,units:=s.first.total},2,some 5,false⟩,
   ⟨{b with key:=82,units:=s.second.total},2,some 10,false⟩]

theorem preserved (z : Facts) (cost : Nat) (s : Periods)
    (h : projected z bankCase cost=some s) (e : Destination.Entry) (he : e ∈ schedule s) :
    z.bond.key=8 ∧ bankCase.claim.key=7 ∧ e.bond.deal=z.bond.deal ∧
    e.bond.source=z.bond.source ∧ e.bond.basis=z.bond.basis ∧
    e.bond.debtor=z.bond.debtor ∧ e.bond.creditor=z.bond.creditor ∧
    e.bond.object=z.bond.object ∧ e.bond.conduct=z.bond.conduct ∧
    (e.bond.key=81 ∧ e.bond.units=s.first.total ∧ e.due=some 5 ∨
     e.bond.key=82 ∧ e.bond.units=s.second.total ∧ e.due=some 10) := by
  obtain ⟨a,b,_,d,i,j,k,l,m,n,_⟩ := (mapped_iff ..).mp ((projected_iff ..).mp h).1
  simp only [schedule,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl
  · exact ⟨a,b,d,i,j,k,l,m,n,Or.inl ⟨rfl,rfl,rfl⟩⟩
  · exact ⟨a,b,d,i,j,k,l,m,n,Or.inr ⟨rfl,rfl,rfl⟩⟩

theorem originalNumbers :
    let z := income 1
    let tryAt := fun b => projected z {bankCase with claim:=b} 10
    tryAt bankCase.claim=some (accounts 110 10) ∧
    tryAt {bankCase.claim with source:=5,basis:=.agreement}=none ∧
    tryAt {bankCase.claim with basis:=.agreement}=none ∧
    tryAt {bankCase.claim with debtor:=20}=none ∧
    tryAt {bankCase.claim with key:=8}=none ∧
    projected {z with bond:={z.bond with deal:=18}} bankCase 10=none ∧
    snapshot .bankEntry 12 1 0 219 10=some (0,0,1,0) ∧
    snapshot .bankEntry 12 1 0 221 10=some (0,0,0,1) := by
  repeat' first | apply And.intro | rfl

def other (s : Periods) (n : Nat) (direct : Bool) :=
  let p : Destination.Payment := ⟨31,⟨12,0⟩,10,20,.money 1,n⟩
  let m : Destination.Message := {payment:=31,byWhom:=10,toWhom:=20,forKey:=82,mode:=.document,sent:=⟨12,0⟩}
  let v := Destination.report Destination.extended p (schedule s)
    (if direct then .only m else .absent) Destination.usual
  (Destination.credited v.rows 81,Destination.credited v.rows 82,v.held,v.unresolved)

theorem boundaries :
    snapshot .bankEntry 11 1 1 100 10 = some (100,10,110,0) ∧
    snapshot .bankEntry 12 1 1 100 10 = some (100,0,20,0) ∧
    snapshot .clientEntry 12 1 1 100 10 = some (100,10,110,0) ∧
    snapshot .clientEntry 13 1 1 100 10 = some (100,0,20,0) ∧
    snapshot .bankEntry 12 0 1 100 10 = some (100,0,10,0) ∧
    snapshot .bankEntry 12 1 0 220 10 = some (0,0,0,0) ∧
    snapshot .bankEntry 12 1 1 220 10 = some (100,0,0,100) ∧
    snapshot .bankEntry 12 1 1 220 10 true = some (0,0,0,0) ∧
    snapshot .bankEntry 12 1 1 219 10 true = some (1,0,0,0) ∧
    snapshot .bankEntry 12 1 1 221 10 true = some (0,0,0,1) ∧
    other (accounts 110 10) 100 true = (0,100,0,none) ∧
    other (accounts 110 10) 100 false = (100,0,0,none) ∧
    other (accounts 110 10) 219 true = (99,120,0,none) ∧
    other (accounts 110 10) 220 true = (0,0,220,some .accounts) ∧
    visible .bankEntry bankCase service {sent 100 with
      book:={(sent 100).book with beneficiary:=12}} ⟨13,0⟩ = none ∧
    visible .bankEntry bankCase service {sent 100 with
      book:={(sent 100).book with toAccount:=120}} ⟨13,0⟩ = none ∧
    visible .bankEntry bankCase service {sent 100 with clientTime:=⟨11,0⟩} ⟨13,0⟩ = none := by
  repeat' first | apply And.intro | rfl

structure Transfer where
  wire : Wire
  second : Bool
  deriving Repr, DecidableEq

def admissible (v : Point) (x : Item Transfer) :=
  x.deal == bankCase.claim.deal && x.time == chosenTime v x.what.wire

def both (v : Point) (t : Moment) (s : Periods) (x y : Item Transfer) :=
  if Trace.ordered [x,y] && admissible v x && admissible v y then do
    let u ← visible v bankCase service x.what.wire t
    let z ← visible v bankCase service y.what.wire t
    let a := change s u x.what.second false
    let b := change a.next z y.what.second false
    some (a,b)
  else none

theorem both_iff (v : Point) (t : Moment) (s : Periods) (x y : Item Transfer)
    (a b : Change) :
    both v t s x y = some (a,b) ↔ Trace.Admissible [x,y] ∧
      x.deal = bankCase.claim.deal ∧ x.time = chosenTime v x.what.wire ∧
      y.deal = bankCase.claim.deal ∧ y.time = chosenTime v y.what.wire ∧
      ∃ u z, visible v bankCase service x.what.wire t = some u ∧
        visible v bankCase service y.what.wire t = some z ∧
        Paid s u x.what.second false a ∧ Paid a.next z y.what.second false b := by
  simp only [both,← change_iff,bind,Option.bind_eq_some,Option.some.injEq,Prod.mk.injEq]
  constructor
  · intro h
    split at h
    · next g =>
      simp only [admissible,Bool.and_eq_true,Trace.ordered_iff,beq_iff_eq] at g
      simp only [bind,Option.bind_eq_some,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨u,k,z,l,rfl,rfl⟩ := h
      exact ⟨g.1.1,g.1.2.1,g.1.2.2,g.2.1,g.2.2,u,z,k,l,rfl,rfl⟩
    · cases h
  · rintro ⟨w,d,e,h,j,u,z,g,l,rfl,rfl⟩
    rw [if_pos (by simp [admissible,Trace.ordered_iff,w,d,e,h,j])]
    simp [g,l]

def first : Item Transfer := ⟨31,17,⟨12,0⟩,⟨sent 100,true⟩⟩
def later (d : Bool) : Item Transfer :=
  ⟨32,17,⟨12,1⟩,⟨{sent 100 with bankTime:=⟨12,1⟩,clientTime:=⟨13,1⟩},d⟩⟩
def pair (x y : Item Transfer) :=
  (both .bankEntry ⟨12,1⟩ (accounts 110 10) x y).map fun z =>
    (z.2.next.first.capital,z.2.next.second.capital,z.1.pending+z.2.pending)

theorem switch :
    pair first (later false) = some (0,20,0) ∧
    pair first (later true) = some (100,0,80) ∧
    pair (later true) first = none ∧
    pair first {(later true) with uid:=31} = none ∧
    pair first {(later true) with time:=⟨12,0⟩} = none ∧
    pair first {(later true) with deal:=18} = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Maintenance.Periods
