import Dogma.SecondaryBatchNetTests


set_option autoImplicit false
set_option maxHeartbeats 7300000
namespace Dogma.Secondary.Triangle.Batch.Answer

theorem onlyOnce {α : Type} {xs ys : List α} (h : Many.Distinct (xs++ys)) :
    ∀ i∈xs,i∉ys := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h with
    | cons a k =>
      intro i hi
      rcases List.mem_cons.mp hi with rfl|m
      · exact fun g => a ((Joint.append ..).mpr (.inr g))
      · exact ih k i m

theorem allSeen {v p a d s f z} (h : decideBill v p a d s=some (f,z)) :
    let u := Notice.seen a s.review
    (∀ i∈events d s,i∉Notice.added u) ∧
    (∀ t∈times d s,t∉Notice.moments u) := by
  obtain ⟨_,⟨_,_,_,_,_,_,_,⟨k,_,j,_⟩⟩,_⟩ := (decision ..).mp h
  rw [List.append_assoc] at k j
  exact ⟨fun i u m => onlyOnce j i u ((Joint.append ..).mpr (.inl m)),
    fun i u m => onlyOnce k i u ((Joint.append ..).mpr (.inl m))⟩

namespace Tests
open Triangle.Tests (priorForty paidMain)
open Notice.Tests (warn)
open Batch.Tests (informed lot packet)
def notice (n : Nat) (t := Moment.mk 10 2) : Notice.File :=
  ⟨none,[{warn 6 with uid:=n,time:=t}],[],.yes⟩
def later (n : Nat) (cut := Moment.mk 10 1) (t := Moment.mk 10 2) :=
  amount {priorForty with cut:=cut} (notice n t) (response priorForty 45)

theorem differentDates :
    later 73=none ∧ later 73 ⟨10,2⟩=none ∧
    later 74=some (60,15,45,true,30,15) ∧ later 74 ⟨10,2⟩=later 74 ∧
    later 71=none ∧ later 60=none ∧ later 61=none ∧ later 42=none ∧
    later 74 ⟨10,1⟩ ⟨11,4⟩=none ∧ later 74 ⟨10,1⟩ ⟨11,1⟩=none ∧
    later 73 ⟨10,1⟩ ⟨12,1⟩=none ∧ later 73 ⟨10,1⟩ ⟨12,2⟩=later 74 ∧
    Opposition.ask .paid priorForty (notice 71) (Opposition.Tests.charge priorForty 45)
      Opposition.Tests.old=none := by
  repeat' first | apply And.intro | rfl

def large := {priorForty with before:=[paidMain 69]}
def numbers : Figures := ⟨109,0,0,0⟩
theorem grossTotal :
    quote (planAt large informed) lot packet=some numbers ∧
    numbers.priorTotal=109 ∧ applied numbers 100=100 ∧ excess numbers 100=9 ∧
    applied numbers 70=70 ∧ excess numbers 70=39 ∧
    checkPay large informed lot packet=some (numbers,⟨70,40,69,60,0,0,60⟩) := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Secondary.Triangle.Batch.Answer
