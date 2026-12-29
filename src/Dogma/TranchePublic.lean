import Dogma.TrancheAccount
set_option autoImplicit false
namespace Dogma.Repeat.Slice
open Life Life.Ledger Revision Integrated Common

structure Finding where
  ledger : Table
  verdict : Support
  low : Example
  high : Example
  ordered : Example
  deriving Repr, DecidableEq

def inspect (o : Order) (t : Table) : Finding :=
  ⟨t,status t,low t,high t,byOrder t o⟩

def examine (z : Integrated.Report) (f : Series.File) (o : Order) :=
  (Series.view z f).map fun d => (d,(obtainTable z f d).map (inspect o))

theorem examine_iff (z f o d a) :
    examine z f o=.ok (d,some a) ↔
      Series.view z f=.ok d ∧ ∃ t, Records z f d t ∧ inspect o t=a := by
  cases e : Series.view z f with
  | error j => simp [examine,e,Except.map]
  | ok m =>
    simp only [examine,e,Except.map,Except.ok.injEq,Prod.mk.injEq,Option.map_eq_some,obtain_iff]
    refine and_congr_right fun h => ?_
    rw [h]
    simp only [←obtain_iff]
    cases obtainTable z f d <;> simp

theorem common (z f o d a) (h : examine z f o=.ok (d,some a)) :
    Valid a.ledger.total ∧ a.verdict=status a.ledger ∧
    Calculated a.ledger a.low ∧ Calculated a.ledger a.high ∧
    (Calculated a.ledger a.ordered ↔ a.ordered.state≠.noFinal) ∧
    ∀ u ∈ d.readings, ∀ x, Calculated a.ledger x → ∀ n, x.state=.fits n →
      Series.nowPaid u.course+n≤x.securedMoney ∧
      Series.limits u.course+n=x.securedMoney := by
  obtain ⟨ready,t,e,rfl⟩ := (examine_iff ..).mp h
  obtain ⟨valid,_,_,each⟩ := counted _ _ _ _ e ready
  have both := endpoints _ valid
  refine ⟨valid,rfl,both.1,both.2,checkOrder t o valid,?_⟩
  intro u p x ok n pass
  have sum := (room_iff _ _ _ ok).mp pass
  obtain ⟨a,b⟩ := each _ p
  change t.repeated+n=x.securedMoney at sum
  rw [a] at sum
  rw [a] at b
  exact ⟨Nat.le_trans (Nat.add_le_add_right b n) (Nat.le_of_eq sum),sum⟩

end Dogma.Repeat.Slice

namespace Dogma.Public
open Life Life.Ledger Revision Integrated Repeat Repeat.Common
def slices (i : Integrated.Request) (p : Policy) (f : Series.File) (o : Slice.Order) :=
  (evaluate (.prior i p) : Except Integrated.Error Integrated.Report).map fun z => Slice.examine z f o

theorem slices_iff (i p f o d a) :
    slices i p f o=.ok (.ok (d,some a)) ↔
      ∃ z, Integrated.Recorded i z ∧ z.passes p=true ∧
        Series.view z f=.ok d ∧ ∃ t, Slice.Records z f d t ∧ Slice.inspect o t=a := by
  simp only [slices,prior,←and_assoc,←Integrated.graph]
  cases g : Integrated.evaluate i p <;> simp [g,Except.map,Slice.examine_iff,and_assoc]

theorem unchangedSeries (i p f o d a) :
    slices i p f o=.ok (.ok (d,a)) →
    series i p f=.ok (.ok d) := by
  simp only [slices,series,prior,Slice.examine]
  cases Integrated.evaluate i p with
  | error e => simp [Except.map]
  | ok z =>
    cases k : Series.view z f <;> simp [Except.map,k]
    exact fun e _ => e

theorem fixedCap (i p f o d a)
    (ok : slices i p f o=.ok (.ok (d,some a))) :
    (a.verdict=.someOnly ↔
      (∃ x, Slice.Calculated a.ledger x ∧ x.securedMoney<a.ledger.repeated) ∧
      (∃ x n, Slice.Calculated a.ledger x ∧ x.state=.fits n)) ∧
    (∀ u ∈ d.readings, ∀ x, Slice.Calculated a.ledger x → ∀ n, x.state=.fits n →
      Series.nowPaid u.course+n≤x.securedMoney ∧
      Series.limits u.course+n=x.securedMoney) := by
  obtain ⟨z,_,_,e⟩ := (slices_iff ..).mp ok
  obtain ⟨_,h,_,_,_,k⟩ := Slice.common _ _ _ _ _ ((Slice.examine_iff z f o d a).mpr e)
  exact ⟨by rw [h,Slice.uncertain],k⟩
end Dogma.Public
