import Dogma.ReturnLedgerTests

set_option autoImplicit false
namespace Dogma.Deposit.Returned.Residue
open Mercy.Notice Ledger




def inspect (x : CaseFile) (t : Moment) :=
  if check x.f x.d x.xs t == some (.out .buyer) && separates x t then
    (issue .throughEnd .final (detail x) t t).filter (fun p => settledNotice p.1)
  else none

theorem result (x t f z) :
    inspect x t = some (f,z) ↔
    Accounted x.f x.d x.xs t (.out .buyer) ∧ separates x t=true ∧ Trace.Admissible x.paid ∧
    (∀ e ∈ x.paid, nonoverlap (detail x) e=true) ∧
    readAt .throughEnd x.f.debt x.letter t=some f ∧
    figure (detail x) t (since .final f)=z ∧ settledNotice f=true := by
  have e : inspect x t=some (f,z) ↔
      check x.f x.d x.xs t = some (.out .buyer) ∧ separates x t=true ∧
      issue .throughEnd .final (detail x) t t=some (f,z) ∧ settledNotice f=true := by
    unfold inspect
    simp only [Bool.and_eq_true,beq_iff_eq]
    split
    next h =>
      rw [and_iff_right h.1,and_iff_right h.2]
      cases issue .throughEnd .final (detail x) t t with
      | none => simp [Option.filter]
      | some p =>
        cases p with
        | mk g y =>
          cases s : settledNotice g <;> simp [Option.filter,s]
          · rintro rfl rfl; exact s
          · rintro rfl rfl; exact s
    next h =>
      exact ⟨(fun w => by cases w),fun k => False.elim (h ⟨k.1,k.2.1⟩)⟩
  rw [e,check_iff,calculated]
  simp [detail,Moment.through,and_assoc]

theorem separateObstacle (x : CaseFile) (t : Moment) (b : Bool) :
    inspect {x with obstacle:=b} t=inspect x t := rfl

theorem agrees (x t f z) :
    Ledger.report x t = some (f,z) ↔ PriceDue x t ∧ inspect x t = some (f,z) := by
  rw [exactReport,result]
  exact ⟨fun h => ⟨h.1,h.1.2.2.2.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

def price (x : CaseFile) (t : Moment) : Option Nat := do
  let (_,z) ← inspect x t
  if gate x t && decide (0 < z.stillDue) then some z.stillDue else none

theorem collectible (x t n) :
    price x t = some n ↔
      PriceDue x t ∧ 0 < n ∧ ∃ f z, inspect x t = some (f,z) ∧ z.stillDue=n := by
  rw [← gate_iff]
  unfold price
  cases e : inspect x t with
  | none => simp
  | some q =>
    obtain ⟨f,z⟩ := q
    cases g : gate x t <;> simp [g]
    constructor
    · rintro ⟨h,rfl⟩; exact ⟨h,f,z,⟨rfl,rfl⟩,rfl⟩
    · rintro ⟨h,_,_,⟨rfl,rfl⟩,rfl⟩; exact ⟨h,rfl⟩

theorem balance (x t f z) (h : inspect x t=some (f,z)) :
    (∀ p, check x.f x.d x.xs t=some p → settled x.f p=0) ∧
    z.forgiven+z.received+z.stillDue=x.f.debt.units ∧
    z.received+z.excess=volume x.f.debt t x.paid ∧
    (z.stillDue=0 ∨ z.excess=0) := by
  obtain ⟨a,_,_,_,_,r,_⟩ := (result ..).mp h
  constructor
  · intro p j
    rw [exclusive _ _ _ _ _ _ ((check_iff ..).mp j) a]
    rfl
  · unfold figure at r
    split at r
    · exact ((arithmetic ..).mp r).2.2.2
    · split at r <;> exact ((arithmetic ..).mp r).2.2.2

theorem changed (x t u z) :
    inspect x t=some (.discharged u,z) ↔
    Accounted x.f x.d x.xs t (.out .buyer) ∧ separates x t=true ∧ Trace.Admissible x.paid ∧
    (∀ e ∈ x.paid, nonoverlap (detail x) e=true) ∧
    Successful .throughEnd x.f.debt x.letter t u ∧
    Accounting x.f.debt.units (volume x.f.debt u x.paid)
      (volume x.f.debt t x.paid) x.limit z := by
  rw [result,discharge]
  simp only [since,settledNotice, and_true]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro h
  exact figureAt (detail x) t u h.2.2.1 z

namespace Examples
open Trials Ledger.Tests
def blocked40 := {trial 40 with obstacle:=true, paid:=[]}
def seventeen := {blocked40 with paid:=[cash 17]}
def papers := {seventeen with f:=paper, d:=tender paper, xs:=splitPath paper .buyer, paid:=[{cash 17 with what:={(cash 17).what with object:=.right 72}}]}
theorem distinguish :
    Ledger.report blocked40 day=none ∧
    inspect blocked40 day=some (.discharged ⟨8,5⟩,⟨40,0,60,0⟩) ∧
    inspect seventeen day=some (.discharged ⟨8,5⟩,⟨40,17,43,0⟩) ∧
    price seventeen day=none ∧ price {seventeen with obstacle:=false} day=some 43 ∧
    inspect {seventeen with letter:=heard} day=some (.objected,⟨0,17,83,0⟩) ∧
    inspect {blocked40 with limit:=100} day=some (.discharged ⟨8,5⟩,⟨100,0,0,0⟩) ∧
    price {blocked40 with obstacle:=false,limit:=100} day=none ∧
    inspect papers day=some (.discharged ⟨8,5⟩,⟨40,17,43,0⟩) ∧
    inspect {papers with paid:=[cash 17]} day=none := by
  repeat' first | apply And.intro | rfl

def eventually := {seventeen with xs:=timeAt 4, letter:={normal with message:={normal.message with time:=⟨8,5⟩}, delivery:=some ⟨8,6⟩}}
theorem reasons :
    inspect seventeen ⟨10,1⟩=none ∧
    inspect {seventeen with xs:=[sent realty,demandAt realty]} day=none ∧
    inspect {seventeen with xs:=apartment 80 .seller} day=none ∧
    inspect {seventeen with xs:=timeAt 2 ++ [disburse realty .buyer 4]} day=none ∧
    inspect {seventeen with paid:=[{cash 17 with uid:=8}]} day=none ∧
    inspect {seventeen with paid:=[{cash 17 with what:={(cash 17).what with recipient:=40}}]} day=none ∧
    inspect {seventeen with xs:=timeAt 4} day=none ∧
    inspect eventually day=some (.discharged ⟨8,6⟩,⟨40,17,43,0⟩) ∧
    price {eventually with obstacle:=false} day=none := by
  repeat' first | apply And.intro | rfl
end Examples
end Dogma.Deposit.Returned.Residue
