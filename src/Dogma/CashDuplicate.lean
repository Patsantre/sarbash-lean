import Dogma.CashConditional
set_option autoImplicit false
namespace Dogma.Plural.ShareBack.Fraction.Cash
open Contract

theorem singleCopy {f xs} (h : duplicate f xs=true) (c) :
    inspect f c xs=inspect {f with terms:=.ordinary} c xs := by
  have n : duplicate {f with terms:=.ordinary} xs=false := by
    apply Bool.eq_false_iff.mpr
    intro j
    obtain ⟨_,_,_,_,_,_,e⟩ := (copyOf ..).mp j
    contradiction
  have a : clear {f with terms:=.ordinary} xs=clear f xs := rfl
  simp only [inspect,forActual,h,n,a,if_true,Bool.false_eq_true,if_false]
  rfl

theorem unsupported {f : Entry} {xs : List Acceptance} {a : Accord}
    (e : f.terms=.set a) (m : a.payer≠f.payer) (h : duplicate f xs=false) (c) :
    inspect f c xs=none := by
  cases w : inspect f c xs with
  | none => rfl
  | some z =>
    have b := ((money ..).mp w).1
    obtain ⟨_,_,_,_,_,_,g⟩ := b
    simp [forActual,h,e,effective,concerns,m] at g

namespace Check
open Contract.Tests (allThree beforePay)
open Fraction.Tests (sample)
def record (x : Deed) := {sample with terms:=.set (accord x (allThree x))}
def other := allThree ifOther
def original := {ifOther with payer:=10}
def changed := {ifOther with terms:=.price [(10,400),(11,400),(12,400)]}

theorem redundant :
    inspect (record ifOther) .yes other=inspect sample .yes other ∧
    inspect (record ifOther) .yes other=some ⟨⟨1200,3⟩,[11,12],⟨1200,3⟩,⟨2400,3⟩⟩ ∧
    inspect (record ifOther) .yes []=none ∧
    inspect (record changed) .yes other=none ∧ inspect (record ifOther) .yes (allThree changed)=none ∧
    inspect (record original) .yes (allThree original)=none ∧
    inspect (record ifOther) .yes (other++allThree original)=none ∧
    inspect {sample with terms:=.unknown} .yes other=none ∧
    inspect (record ifOther) .unknown other=none := by
  repeat' first | apply And.intro | rfl
end Check
end Dogma.Plural.ShareBack.Fraction.Cash
