import Dogma.CoverOptions



set_option autoImplicit false
namespace Dogma.Redress.Release.Worth.Ending.Consistency
open Delay

theorem original (s t ys) (h : verified s t ys=true) :
    ∀ i,i<s.o.lot.units → lateDebt (calendar s) i s.miss=true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,d,_⟩ := (full ..).mp h
  exact fun i x => ((allParts ..).mp d).2.2 i (Nat.zero_le i) x

theorem common (a t) :
    Sign.reason (question a) t=Sign.reason (opinion a.c.facts a.b) t := rfl

theorem sameDate (a : Act) (t ys) (h : verified a.c.facts t ys=true)
    (z : a.c.facts.buy=some a.b) :
    Sign.reason (question a) t=.yes ∧
    ∀ i,i<a.c.facts.o.lot.units →
      lateDebt (calendar a.c.facts) i a.c.facts.miss=true ∧
      lateDebt (calendar a.c.facts) i a.b.deal.agreed=true := by
  have p := (closedUnder _ _ _ _ h z).1
  obtain ⟨b,g,u,j⟩ := (Sign.established ..).mp p
  have l := ((full ..).mp h).2.2.2.1
  have r : Sign.reason (question a) t=.yes := by
    rw [common,Sign.established]
    refine ⟨?_,g,u,j⟩
    simp only [Moment.through_iff] at b l ⊢
    omega
  refine ⟨r,?_⟩
  exact Sign.delay (question a) t (by rw [r];rfl)

theorem consistent (a xs t d i m v p w)
    (h : w ∈ Options.variants a xs t d i m v p) :
    Sign.reason (question a) t=.yes ∧
    ∀ j,j<a.c.facts.o.lot.units →
      lateDebt (calendar a.c.facts) j a.c.facts.miss=true ∧
      lateDebt (calendar a.c.facts) j a.b.deal.agreed=true := by
  obtain ⟨g,_,e,_⟩ := (Options.plans ..).mp h
  have b := ((Retention.answers _ _ _ _ _ _ w.entry.account w.entry.net w.entry.may).mp e).1
  have u := ((Worth.result ..).mp b).1.1
  exact sameDate _ _ _ ((full ..).mpr u) (by
    simp only [Options.book,Bool.and_eq_true,beq_iff_eq] at g
    exact g.1)

theorem blocked (a : Act) (xs t d i m v p) (j : Nat) (k : j<a.c.facts.o.lot.units)
    (q : prevents (calendar a.c.facts) j a.b.deal.agreed=true) :
    Options.variants a xs t d i m v p=[] := by
  have no (w : Options.Version) (h : w∈Options.variants a xs t d i m v p) : False := by
    have bad := (excludes _ _ _ q).1
    have good := (consistent _ _ _ _ _ _ _ _ _ h).2 j k |>.2
    exact Bool.noConfusion (good.symm.trans bad)
  cases e : Options.variants a xs t d i m v p with
  | nil => rfl
  | cons w ws => exact False.elim (no w (by simp [e]))

end Dogma.Redress.Release.Worth.Ending.Consistency
