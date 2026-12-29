import Dogma.DepositCases
import Dogma.First



set_option autoImplicit false
namespace Dogma.Deposit

def noticeEvent (e : Step) := e.what.move == .told
def boundary (e : Step) (duration : Nat) : Moment := ⟨e.time.day + duration,e.time.pos⟩
def waited (xs : Tape) (t : Moment) (duration : Nat) :=
  (Trace.initial noticeEvent (part xs t)).any (fun e => (boundary e duration).earlier t)

theorem waited_iff (xs : Tape) (t : Moment) (duration : Nat) :
    waited xs t duration = true ↔
      ∃ e, (Trace.Admissible (part xs t) ∧ Trace.First noticeEvent (part xs t) e) ∧
        (boundary e duration).earlier t = true := by
  simp only [waited,← Trace.initial_iff]
  cases Trace.initial noticeEvent (part xs t) <;> simp [Option.any]

inductive Policy where | quotation | publicUse | privateUse (span : Nat)
  deriving Repr, DecidableEq
inductive Response where | outside | closed | demandable | wait | state
  deriving Repr, DecidableEq

def proposal (xs : Tape) (t : Moment) (uninterested alreadyPaid : Bool) :
    Phase → Policy → Response
  | .out _, _ => .closed
  | .held, .quotation => .demandable
  | .held, .publicUse => if uninterested && alreadyPaid then .state else .outside
  | .held, .privateUse n =>
      if !uninterested then .outside else if waited xs t n then .demandable else .wait

def result (f : File) (d : Contribution) (xs : Tape) (t : Moment)
    (u a : Bool) (policy : Policy) :=
  (check f d xs t).map (fun p => proposal xs t u a p policy)

theorem compare_iff (f : File) (d : Contribution) (xs : Tape) (t : Moment)
    (u a : Bool) (n : Nat) :
    (result f d xs t u a .quotation = some .demandable ↔ Accounted f d xs t .held) ∧
    (result f d xs t u a .publicUse = some .state ↔ Accounted f d xs t .held ∧ u = true ∧ a = true) ∧
    (result f d xs t u a (.privateUse n) = some .demandable ↔
      Accounted f d xs t .held ∧ u = true ∧ waited xs t n = true) := by
  simp only [result,← check_iff]
  cases check f d xs t with
  | none => simp
  | some p =>
    cases p with
    | out => simp [proposal]
    | held => cases u <;> cases a <;> cases h : waited xs t n <;> simp [proposal,h]

def claim (f : File) (d : Contribution) (xs : Tape) (t : Moment) (y : Yield) :=
  if check f d xs t == some .held && fits d .text .held y then
    some (f.debt.object,f.debt.units,y.total) else none

theorem capital_and_gain (f : File) (d : Contribution) (xs : Tape) (t : Moment) (y : Yield)
    (o : Object) (c n : Nat) :
    claim f d xs t y = some (o,c,n) ↔ Accounted f d xs t .held ∧
      y.account = d.receipt.uid ∧ y.paidBuyer = 0 ∧ y.paidSeller = 0 ∧
      f.debt.object = o ∧ f.debt.units = c ∧ y.total = n := by
  have w : fits d .text .held y = true ↔
      y.account = d.receipt.uid ∧ y.paidBuyer = 0 ∧ y.paidSeller = 0 := by
    simp only [fits_iff]
    constructor
    · rintro ⟨h,_,v,z⟩
      have q : ¬0 < y.paidBuyer := fun b => v b
      have r : ¬0 < y.paidSeller := fun b => (z b).1
      exact ⟨h,by omega,by omega⟩
    · rintro ⟨h,b,s⟩; simp [h,b,s]
  simp only [claim,Bool.and_eq_true,beq_iff_eq,w,← check_iff]
  split <;> simp_all [and_assoc]

namespace Trials
def compareAt (xs : Tape) (t : Moment) (u a : Bool) (p : Policy) :=
  result money (tender money) xs t u a p
def warning := [advise money]
theorem theories :
    compareAt warning ⟨8,0⟩ true true (.privateUse 2) = some .wait ∧
    compareAt warning ⟨8,1⟩ true true (.privateUse 2) = some .wait ∧
    compareAt warning ⟨8,2⟩ true true (.privateUse 2) = some .demandable ∧
    compareAt [act money 2 7 1 .told] ⟨8,2⟩ true true (.privateUse 2) = some .wait ∧
    compareAt [] ⟨9,2⟩ true true (.privateUse 2) = some .wait ∧
    compareAt [] ⟨5,1⟩ true true .quotation = some .demandable ∧
    compareAt warning ⟨7,1⟩ true true .publicUse = some .state ∧
    compareAt warning ⟨7,1⟩ true false .publicUse = some .outside ∧
    compareAt warning ⟨7,1⟩ false true .publicUse = some .outside ∧
    compareAt (path 1 1) ⟨9,2⟩ true true (.privateUse 2) = some .closed := by decide

theorem before_pay :
    claim money (tender money) (splitPath money .seller) ⟨8,2⟩ ⟨1,5,0,0⟩ = some (.money 1,100,5) ∧
    claim money (tender money) (splitPath money .seller) ⟨8,3⟩ ⟨1,5,0,0⟩ = none ∧
    claim money (tender money) [] moment ⟨55,5,0,0⟩ = none := by decide
end Trials
end Dogma.Deposit
