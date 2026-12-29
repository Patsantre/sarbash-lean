import Dogma.RecourseExamples
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Dogma.Plural.ShareBack
open Passive

def localSteps (b : Debt) (u : Moment) (es : List Step) :=
  Trace.snapshot es b.file.deal u

namespace Pair
structure PaymentBalance where
  initial : Shift
  first : Account
  second : Account
  deriving Repr, DecidableEq



def outstanding (b : Debt) (p q : Person) (t u : Moment) (a : Accord)
    (own : Bool) (es : List Step) := do
  let xs := localSteps b u es
  if t.through u && cleanBefore b.file q p t xs && cleanBefore b.file p q t xs then
    let s ← agree b p q xs t a own
    return PaymentBalance.mk s (settle s.fromFirst (repaid b.file q p t u xs))
      (settle s.fromSecond (repaid b.file p q t u xs))
  else none

theorem exactBalances (b p q t u a own es y) :
    outstanding b p q t u a own es=some y ↔
    let xs := localSteps b u es
    t.through u=true ∧ cleanBefore b.file q p t xs=true ∧ cleanBefore b.file p q t xs=true ∧
    agree b p q xs t a own=some y.initial ∧
    Balances y.initial.fromFirst (repaid b.file q p t u xs) y.first ∧
    Balances y.initial.fromSecond (repaid b.file p q t u xs) y.second := by
  cases y
  simp only [outstanding,←settle_iff]
  split
  · next h =>
    simp only [Bool.and_eq_true,and_assoc] at h
    simp [bind,Option.bind_eq_some,h.1,h.2.1,h.2.2]
    constructor
    · rintro ⟨s,k,rfl,c,d⟩;exact ⟨k,c,d⟩
    exact fun ⟨k,c,d⟩ => ⟨_,k,rfl,c,d⟩
  · next h =>
    simp only [Bool.and_eq_true,and_assoc] at h
    exact iff_of_false (by intro k;cases k) (fun w => h ⟨w.1,w.2.1,w.2.2.1⟩)

theorem remaining (b p q t u a own es y) (h : outstanding b p q t u a own es=some y) :
    (y.first.openAmount=0 ∨ y.second.openAmount=0) ∧
    y.first.openAmount=y.initial.fromFirst-repaid b.file q p t u (localSteps b u es) ∧
    y.second.openAmount=y.initial.fromSecond-repaid b.file p q t u (localSteps b u es) := by
  obtain ⟨_,_,_,k,r,s⟩ := (exactBalances ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,z⟩ := (agree_iff ..).mp k
  simp only [Balances] at r s
  omega

def sequence (es : List Step) (t := 6) :=
  outstanding Trials.flat 10 11 ⟨2,3⟩ ⟨2,t⟩ pact true (payments 40 60 ++ es)

theorem afterTen :
    sequence []=some ⟨⟨10,0⟩,⟨0,10,0⟩,⟨0,0,0⟩⟩ ∧
    sequence [wire 4 10 11 10] 3=sequence [] ∧
    sequence [wire 4 10 11 10]=some ⟨⟨10,0⟩,⟨10,0,0⟩,⟨0,0,0⟩⟩ ∧
    sequence [wire 4 10 11 4,wire 6 10 11 6]=sequence [wire 4 10 11 10] ∧
    sequence [wire 4 10 11 15]=some ⟨⟨10,0⟩,⟨10,0,5⟩,⟨0,0,0⟩⟩ ∧
    sequence [wire 4 11 10 10]=some ⟨⟨10,0⟩,⟨0,10,0⟩,⟨0,0,10⟩⟩ ∧
    sequence [wire 4 10 11 10,wire 4 10 11 10]=none ∧
    sequence [wire 3 10 11 10]=none ∧
    sequence [wire 4 10 12 10]=sequence [] := by
  repeat' first | apply And.intro | rfl

end Pair
end Dogma.Plural.ShareBack
