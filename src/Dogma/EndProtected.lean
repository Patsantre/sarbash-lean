import Dogma.EndByCause
import Dogma.ImpedimentJoin
set_option autoImplicit false
namespace Dogma.Personal.End.Other.Original
open Impediment (Cover)



def read (z : Cover) (b : Dogma.Bond) (t : Moment) (d : Document)
    (v : Reading) (ds : List Demand) :=
  if z.original=b then remaining b z.surety t d v ds else none

theorem ended (z b t d v ds n) : read z b t d v ds=some n ↔
    z.original=b ∧ linked b z.surety t ∧ Complete b t d ∧ n=0 := by
  by_cases h : z.original=b <;> simp [read,h,outcome]

theorem unique (z b g t t' d d' v v' ds ds' n m)
    (h : read z b t d v ds=some n) (j : read z g t' d' v' ds'=some m) :
    b=g ∧ n=m := by
  obtain ⟨a,_,_,rfl⟩ := (ended ..).mp h
  obtain ⟨k,_,_,rfl⟩ := (ended ..).mp j
  exact ⟨a.symm.trans k,rfl⟩
end Dogma.Personal.End.Other.Original
