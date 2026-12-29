import Dogma.CoveragePayment



set_option autoImplicit false
namespace Dogma.Personal.End
open Obligations.Surety (FilingRoute)

structure Bond where
  debt : Key
  warranty : Key
  lender : Person
  guarantor : Person
  opens : Moment
  closes : Moment
  due : Moment
  cap : Nat
structure Demand where
  debt : Key
  warranty : Key
  source : Person
  target : Person
  sent : Moment
  route : FilingRoute
  lo : Nat
  hi : Nat
inductive Cause where
  | paid | offset | substitute | release | impossible | liquidation | contractOnly
  deriving DecidableEq
structure Reading where
  letter : Bool := false
  concurrentFirst : Bool := false

def addressed (b : Bond) (d : Demand) :=
  d.debt == b.debt && d.warranty == b.warranty && d.source == b.lender && d.target == b.guarantor &&
    b.opens.through d.sent && d.sent.through b.closes && b.due.earlier d.sent

def timely (v : Reading) (cut : Moment) (d : Demand) :=
  (v.letter || d.route != .informalDemand) &&
    (d.sent.earlier cut || (v.concurrentFirst && d.sent == cut))

def matchesUnit (v : Reading) (b : Bond) (cut : Moment) (i : Nat) (d : Demand) :=
  addressed b d && timely v cut d && decide (d.lo ≤ i) && decide (i < d.hi)

def keeps (v : Reading) (b : Bond) (cut : Moment) (ds : List Demand)
    (unpaid : Nat → Bool) (cause : Cause) (i : Nat) :=
  decide (i < b.cap) && unpaid i &&
    (cause == .contractOnly || (cause == .liquidation && ds.any (matchesUnit v b cut i)))

def Saved (v : Reading) (b : Bond) (cut : Moment) (ds : List Demand)
    (unpaid : Nat → Bool) (cause : Cause) (i : Nat) :=
  i < b.cap ∧ unpaid i = true ∧ (cause = .contractOnly ∨ (cause = .liquidation ∧
    ∃ d ∈ ds, d.debt = b.debt ∧ d.warranty = b.warranty ∧ d.source = b.lender ∧
      d.target = b.guarantor ∧ b.opens.through d.sent = true ∧ d.sent.through b.closes = true ∧
      b.due.earlier d.sent = true ∧ (v.letter = true ∨ d.route ≠ .informalDemand) ∧
      (d.sent.earlier cut = true ∨ v.concurrentFirst = true ∧ d.sent = cut) ∧ d.lo ≤ i ∧ i < d.hi))

theorem unit_iff (v b cut ds unpaid cause i) :
    keeps v b cut ds unpaid cause i = true ↔ Saved v b cut ds unpaid cause i := by
  simp only [keeps,Saved,matchesUnit,addressed,timely,Bool.and_eq_true,Bool.or_eq_true,
    List.any_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,and_assoc]

def count (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count f n + if f n then 1 else 0

theorem maximum (f : Nat → Bool) (n : Nat) : count f n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => simp only [count]; split <;> omega

theorem once (v b cut ds unpaid cause) :
    keeps v b cut (ds ++ ds) unpaid cause = keeps v b cut ds unpaid cause := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [unit_iff,unit_iff]
  simp only [Saved,Joint.append,or_self]

theorem terminated (v b cut ds unpaid cause) (h : cause ≠ Cause.liquidation)
    (k : cause ≠ Cause.contractOnly) (i) :
    keeps v b cut ds unpaid cause i = false := by
  simp [keeps,h,k]

def principal : Bond := ⟨1,2,3,4,⟨1,0⟩,⟨10,0⟩,⟨2,0⟩,100⟩
def petition : Demand := ⟨1,2,3,4,⟨6,1⟩,.court,0,60⟩
def letter := {petition with route:=.informalDemand}
def survive (ds : List Demand) (v : Reading := {}) (paid := 0) (cause := Cause.liquidation) :=
  count (keeps v principal ⟨6,2⟩ ds (fun n => decide (paid ≤ n)) cause) principal.cap

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4500000 in
theorem overlap :
    survive [] = 0 ∧ survive [] {} 0 .contractOnly = 100 ∧
    survive [petition] = 60 ∧ survive [petition,petition] = 60 ∧
    survive [petition,{petition with lo:=60,hi:=120}] = 100 ∧
    survive [petition,{petition with lo:=40,hi:=80}] = 80 ∧
    survive [petition,{petition with lo:=40,hi:=80}] {} 25 = 55 ∧
    survive [petition] {} 100 = 0 ∧ survive [letter] = 0 ∧ survive [letter] {letter:=true} = 60 ∧
    survive [{petition with target:=5}] = 0 ∧ survive [{petition with warranty:=3}] = 0 ∧
    survive [{petition with sent:=⟨6,3⟩}] = 0 ∧ survive [{petition with sent:=⟨6,2⟩}] = 0 ∧
    survive [{petition with sent:=⟨6,2⟩}] {concurrentFirst:=true} = 60 ∧
    survive [{petition with sent:=⟨2,0⟩}] = 0 := by
  repeat' first | apply And.intro | rfl


def one (paid filing qty right : Nat) :=
  let due := (Cash.left ⟨1400,700⟩ paid).secured
  let z := if right == 1 then min qty due else 0
  (due,if filing < 6 then z else 0,if filing ≤ 6 then z else 0)

theorem distinct (paid f q r : Nat) :
    (one paid f q r).2.1 ≠ (one paid f q r).2.2 ↔
      r=1 ∧ f=6 ∧ 0 < q ∧ paid < 2100 := by
  dsimp only [one]
  rw [(Cash.payment _ _).1]
  simp only [beq_iff_eq]
  repeat' first | split | omega

end Dogma.Personal.End
