import Dogma.CashDuplicate
set_option autoImplicit false
namespace Dogma.Plural.ShareBack.Fraction.Cash
open Contract

theorem provedAt {f xs} (h : duplicate f xs=true) :
    ∃ d,d.duty=f.b.file ∧ d.payer≠f.payer ∧ d.payer∈ids f ∧
      f.terms=.set (accord d (atCut f xs)) ∧
      ∀ p∈ids f,∃ a∈xs,a.who=p ∧ a.deed=d ∧
        a.signed.through d.startAt=true ∧ a.signed.through f.t=true := by
  obtain ⟨a,_,j,k,m,y,e⟩ := (copyOf ..).mp h
  refine ⟨_,j,k,m,e,?_⟩
  intro p g
  obtain ⟨z,b,r,s,u⟩ := (assent ..).mp y p (j.symm ▸ g)
  obtain ⟨n,t⟩ := List.mem_filter.mp b
  exact ⟨_,n,r,s,u,t⟩

theorem assentAt {f : Entry} {d : Deed} (e : d.startAt.through f.t=true) (xs) :
    allParties d (atCut f xs)=allParties d xs := by
  apply Bool.eq_iff_iff.mpr
  rw [assent,assent]
  constructor
  · intro w p m
    obtain ⟨a,r,k,t,b⟩ := w p m
    exact ⟨a,(List.mem_filter.mp r).1,k,t,b⟩
  intro w p m
  obtain ⟨a,r,k,t,b⟩ := w p m
  refine ⟨a,List.mem_filter.mpr ⟨r,?_⟩,k,t,b⟩
  show a.signed.through f.t=true
  simp only [Moment.through_iff] at *
  omega

theorem arbitrary (f xs) : clear f xs=true ↔
    ∀ d,textInForce f xs d=false ∧ clash f xs d=false := by
  rw [clear_iff]
  constructor
  · intro g d
    by_cases y : allParties d xs=true
    · obtain ⟨a,m,_,rfl,_⟩ := (assent ..).mp y d.duty.group.payers.one (by simp [Parties.Side.ids])
      exact g a m
    simp [textInForce,clash,y]
  exact fun h a _ => h a.deed

theorem clearAt (f xs) : clear f (atCut f xs)=clear f xs := by
  apply Bool.eq_iff_iff.mpr
  rw [arbitrary,arbitrary]
  apply forall_congr'
  intro d
  cases e : d.startAt.through f.t
  · simp [textInForce,clash,e]
  simp [textInForce,clash,assentAt e]

theorem fixedAt (f xs) : atCut f (atCut f xs)=atCut f xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold atCut at *
    cases e : a.signed.through f.t <;> simp [List.filter,e,ih]

theorem noFuture (f c xs) : inspect f c (atCut f xs)=inspect f c xs := by
  have k : duplicate f (atCut f xs)=duplicate f xs := by simp [duplicate,fixedAt]
  simp only [inspect,forActual,k,clearAt]

namespace Check
open Contract.Tests (allThree)
open Fraction.Tests (sample)
open ShareBack.Trials (issue)

def nextYear := {ifOther with startAt:=⟨7,1⟩}
def signatures (t : Moment) (d : Deed) :=
  (allThree d).map fun a => {a with signed:=t}
def reference := record nextYear

theorem dates :
    inspect reference .yes (allThree nextYear)=none ∧
    inspect reference .yes (signatures issue nextYear)=inspect sample .yes [] ∧
    inspect reference .yes (signatures ⟨2,4⟩ nextYear)=none ∧
    inspect {reference with t:=⟨2,4⟩} .yes (signatures ⟨2,4⟩ nextYear)=inspect sample .yes [] ∧
    inspect reference .yes [⟨10,issue,nextYear⟩,⟨11,issue,nextYear⟩,⟨12,⟨2,4⟩,nextYear⟩]=none ∧
    inspect reference .yes (signatures issue nextYear++allThree nextYear)=inspect sample .yes [] ∧
    inspect sample .yes (allThree nextYear)=inspect sample .yes [] ∧
    inspect sample .yes (signatures issue {nextYear with payer:=10})=inspect sample .yes [] ∧
    inspect {sample with t:=⟨7,1⟩} .yes (signatures issue {nextYear with payer:=10})=none := by
  repeat' first | apply And.intro | rfl
end Check
end Dogma.Plural.ShareBack.Fraction.Cash
