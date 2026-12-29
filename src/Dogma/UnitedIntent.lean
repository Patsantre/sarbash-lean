import Dogma.FutureIntent

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Redress.Fault.Intent.Agreement

theorem admitted (a d t f u) (h : assess a d t f=some u) :
    establish (degree a (record a.close t)) (indications a d (record a.close t))
      (locked a.close t) f=some u ∧ resolve .business .text (merged a d t) t≠.inconsistent := by
  unfold assess at h
  split at h
  · contradiction
  split at h
  · contradiction
  · rename_i ok; exact ⟨h,by simpa using ok⟩

theorem noFault (a d t f u) (h : assess a d t f=some u)
    (k : care a.review (record a.close t)=.yes) : u=.absence := by
  have e := (admitted _ _ _ _ _ h).1
  unfold indications at e
  rw [k] at e
  cases g : degree a (record a.close t) with
  | none =>
    cases v : visible d (record a.close t) <;> simp [v,g,establish,attitude,Evidence.meet] at e
    all_goals exact e.symm
  | some x =>
    cases x <;> cases v : visible d (record a.close t) <;>
      simp [v,g,establish,attitude,Evidence.meet] at e
    all_goals exact e.symm

theorem riskLimited (a z c d t u n) (h : applyTo a z c d t=some (u,n))
    (k : care a.review (record a.close t)=.yes) (less : c.cap<z.units) :
    u=.absence ∧ n=c.cap := by
  obtain ⟨_,_,w,g⟩ := (accounts ..).mp h
  have p := noFault _ _ _ _ _ w k
  have v := (status .literal .joint c.signed a.breach.event u c.cap z.units less).mpr (.inr p)
  exact ⟨p,Option.some.inj (g.symm.trans v)⟩

theorem sameProof (a : File) (d : Finding) (t : Moment)
    (g : a.grade=none) (w : visible d (record a.close t)=.yes) :
    merged a d t={a with grade:=some (d.atTime,.deliberate)} := by
  simp [merged,degree,g,w,Option.filter]

open Trials
def test (a : File) (d : Finding) := applyTo a harm (term (day 1)) d (day 6)
def careful := file true yes yes 6
def storeCase := {kept (day 3) .deliberate with grade:=none}
theorem sharedData :
    test careful yes=none ∧ test {careful with grade:=some (day 4,.deliberate)} missing=none ∧
    test careful missing=some (.absence,30) ∧ test careful no=some (.absence,30) ∧
    test storeCase yes=some (.intent,90) ∧
    test (kept (day 3) .deliberate) missing=some (.intent,90) ∧
    test (kept (day 3) .deliberate) no=none ∧ test (kept (day 3) .simple) yes=none ∧
    test (kept (day 3) .simple) missing=none ∧
    test (kept (day 3) .gross) missing=some (.absence,30) ∧
    test storeCase ⟨day 7,.yes⟩=none ∧ test storeCase ⟨day 6,.yes⟩=some (.intent,90) ∧
    test (history 0) missing=some (.burden,90) := by repeat' first | apply And.intro | rfl
end Dogma.Redress.Fault.Intent.Agreement
