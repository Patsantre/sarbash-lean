import Dogma.DepositGrounds
set_option autoImplicit false
namespace Dogma.Deposit.Neutral

inductive Interest where | absent | present | unknown deriving Repr, DecidableEq
inductive Answer where
  | barred | conflict | inquire | destination | incomplete | recorded (units : Nat)
  deriving Repr, DecidableEq

def check (f : File) (d : Contribution) (t : Moment) (i : Interest) : Answer :=
  if !access f then .barred
  else if f.context.issue == .rivals f.office.who || i == .present then .conflict
  else if i == .unknown then .inquire
  else if d.forWhom != f.debt.creditor then .destination
  else if effect f d t then .recorded f.debt.units else .incomplete

theorem recorded (f d t i n) : check f d t i = .recorded n ↔
    f.context.issue ≠ .rivals f.office.who ∧ i = .absent ∧ Effective f d t ∧ f.debt.units = n := by
  have a : Effective f d t → access f = true := fun h => (access_basis f).mpr h.1
  have b : Effective f d t → d.forWhom = f.debt.creditor := fun h => h.2.1.2.1
  cases i <;> by_cases e : Effective f d t <;>
    simp [check,effect_iff,e] <;> repeat' first | split | simp_all

theorem dispute (f : File) (d t i) (h : access f = true)
    (g : f.context.issue = .rivals f.office.who) :
    check f d t i = .conflict := by simp [check,h,g]

open Trials
def probe (r p : Nat) (i : Interest := .absent) :=
  let f := conflict r true
  let d := {tender f with forWhom:=p}
  (access f,creditedAtEntry f d moment,check f d moment i)

theorem posting :
    probe 40 20 = (true,100,.conflict) ∧
    probe 21 21 = (true,0,.destination) ∧
    probe 21 20 = (true,100,.recorded 100) ∧
    probe 21 20 .unknown = (true,100,.inquire) ∧
    probe 21 20 .present = (true,100,.conflict) := by
  repeat' first | apply And.intro | rfl
end Dogma.Deposit.Neutral
