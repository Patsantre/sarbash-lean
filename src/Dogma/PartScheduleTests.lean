import Dogma.PartSchedule
import Dogma.WholeTrials
import Dogma.PartRefusalTests
set_option autoImplicit false
namespace Dogma.Instalments.Schedule
structure Review where
  reference : Key
  source : Option Basis
  before : Nat
  afterReceipt : Nat
  totalLeft : Nat
  deriving Repr, DecidableEq

def answer (f : File) (v : Mode) (past : List (Item Delivery)) (e : Item Delivery) := do
  let n::tail ← process f v past | none
  let i := past.length
  let b := targets f v i n tail
  if Trace.ordered (past++[e]) && step f v i n tail e && due f v i n tail e then
    some (Review.mk b.key (if n<b.units then some (source f.source) else none)
      b.units (b.units-n) (amount tail))
  else none

theorem qualified (f v past e z) (ok : answer f v past e=some z) :
    ∃ n tail, process f v past=some (n::tail) ∧
      Trace.Admissible (past++[e]) ∧
      step f v past.length n tail e=true ∧ due f v past.length n tail e=true ∧
      z.totalLeft=amount tail ∧ z.afterReceipt+e.what.units=z.before := by
  unfold answer at ok
  cases h : process f v past with
  | none => simp [h] at ok
  | some ns =>
    cases ns with
    | nil => simp [h] at ok
    | cons n tail =>
      simp only [h,Option.bind_some] at ok
      change (if _ then some _ else none) = some z at ok
      split at ok
      · next p =>
        cases ok
        simp only [Bool.and_eq_true] at p
        obtain ⟨⟨j,k⟩,u⟩ := p
        refine ⟨n,tail,rfl,(Trace.ordered_iff ..).mp j,k,u,rfl,?_⟩
        have eq := ((matchesSlot ..).mp k).2.2
        cases v <;> simp [targets,eq] <;> omega
      · cases ok

namespace Tests
def flat : File := ⟨{price.debt with units:=120},.housing 1 40,1,[40,40,40]⟩
def pay (month k : Nat) := {offer 40 month with uid:=month,what:={(offer 40 month).what with forKey:=k}}
theorem monthly :
    answer flat .overall [pay 1 7] (pay 2 7)=some ⟨7,some .law,80,40,40⟩ ∧
    answer flat .separate [pay 1 8] (pay 2 9)=some ⟨9,none,40,0,40⟩ ∧
    process flat .overall [pay 1 7,pay 2 7,pay 3 7]=some [] ∧
    process flat .separate [pay 1 8,pay 2 9,pay 3 10]=some [] ∧
    answer flat .separate [pay 1 8] (pay 2 8)=none ∧
    answer flat .overall [pay 1 7] (pay 3 7)=none ∧
    answer flat .overall [pay 1 7] {pay 2 7 with uid:=1}=none ∧
    answer flat .overall [pay 1 7] (offer 39 2)=none ∧
    answer {flat with parts:=[39,41,40]} .overall [] (offer 39 1)=none := by decide

def service : File := ⟨teeth.debt,.service 12,1,[30,70]⟩
def event (i n : Nat) :=
  {offer n i with uid:=i,what:={(offer n i).what with object:=.service 12}}
theorem stages :
    answer service .overall [] (event 1 30)=some ⟨7,some .nature,100,70,70⟩ ∧
    answer service .overall [event 1 30] (event 2 70)=some ⟨7,none,70,0,0⟩ ∧
    answer service .overall [event 1 30] (event 2 30)=none ∧
    answer service .overall [] (event 2 70)=none ∧
    answer {service with source:=.service 13} .overall [] (event 1 30)=none := by decide
end Tests
end Dogma.Instalments.Schedule
