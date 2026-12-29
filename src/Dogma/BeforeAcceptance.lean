import Dogma.SellerObstacleTests
set_option autoImplicit false
namespace Dogma.Deposit.Price.Obstacle.Before
open Redress.Delay



def overdue (r : Route) (p : Option Contribution) (xs : Tape) (t : Moment) (i : Nat) :=
  match r.ends with
  | none => none
  | some finish =>
    if Price.hear r p xs t=some Price.State.outstanding ∧ r.original.payment.time.earlier finish=true ∧
        i<r.original.atPlace.claim.units ∧ r.original.due.earlier t=true then
      some (lateDebt (schedule r.original finish) i t)
    else none

def Protected (r : Route) (p : Option Contribution) (xs : Tape) (t : Moment) (i : Nat) :=
  ∃ finish, r.ends=some finish ∧ known r t=true ∧ seen p t=none ∧ part xs t=[] ∧
    r.original.accepted=false ∧ r.original.payment.time.earlier finish=true ∧
    i<r.original.atPlace.claim.units ∧ r.original.due.earlier t=true ∧
    excused r.original=true ∧ t.earlier finish=true

theorem period (r p xs t i) : overdue r p xs t i=some false ↔ Protected r p xs t i := by
  cases u : r.ends with
  | none => simp [overdue,Protected,u]
  | some finish =>
    unfold overdue
    rw [u]
    simp only [Protected,u,Option.some.injEq,exists_eq_left]
    by_cases size : i<r.original.atPlace.claim.units
    · cases past : r.original.due.earlier t
      · simp [past]
      · simp [refused,atRisk _ _ _ _ size past,size,past,and_assoc]
    · simp [size]

theorem different (r p xs t i v given) (h : overdue r p xs t i=some false) :
    r.original.atPlace.claim.debtor≠r.original.atPlace.claim.creditor ∧
    left r p xs t=some r.original.atPlace.claim.units ∧ condition v r p xs t given=some false := by
  obtain ⟨_,_,k,o,n,b,_⟩ := (period ..).mp h
  have diff := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp k).1).2
  have no := (refused ..).mpr ⟨k,o,n,b⟩
  exact ⟨by simpa using diff,by simp [left,no,credited],privateOnly _ _ _ _ _ _ no⟩

open Trials
open Dogma.Deposit.Price.Tests

def timed := {r with ends:=some ⟨6,3⟩}
def self := {timed with original:={r.original with
  atPlace:={r.original.atPlace with claim:={r.original.atPlace.claim with creditor:=10}}
  payment:={r.original.payment with what:={r.original.payment.what with recipient:=10}}}}

theorem prior :
    excused self.original=true ∧ overdue self none [] ⟨5,0⟩ 0=none ∧
    overdue timed none [] ⟨5,0⟩ 0=some false ∧
    overdue timed none [] ⟨6,2⟩ 99=some false ∧ overdue timed none [] ⟨6,3⟩ 99=some true ∧
    overdue timed none [] ⟨6,3⟩ 100=none ∧ overdue timed none [] ⟨4,2⟩ 0=none ∧
    overdue timed (some d) [] ⟨5,0⟩ 0=some false ∧
    overdue timed (some d) [] ⟨5,1⟩ 0=none ∧
    overdue {timed with original:=offer true} none [] ⟨5,0⟩ 0=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Deposit.Price.Obstacle.Before
