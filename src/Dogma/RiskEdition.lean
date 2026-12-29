import Dogma.RiskCauses



set_option autoImplicit false
namespace Dogma.Indemnify.Causes.Edition

structure Attachment where
  clause : Agreement
  method : Measure.Supplement
  proven : Evidence
  deriving DecidableEq, Repr

def linked (f : File) (x : Attachment) :=
  x.proven==Evidence.yes && x.clause==f.terms && f.extra==some x.method &&
    Measure.applies x.clause x.method
def consistent (f : File) (p : Option Attachment) :=
  match p with
  | none => f.extra.isNone
  | some x => linked f x

theorem version (f x) : consistent f (some x)=true ↔
    x.proven=.yes ∧ x.clause=f.terms ∧ f.extra=some x.method ∧
      Measure.applies f.terms x.method=true := by
  simp [consistent,linked,and_assoc]
  intro _ e _
  rw [e]

theorem same (f g x) (a : consistent f (some x)=true) (b : consistent g (some x)=true) :
    f.terms=g.terms ∧ f.extra=g.extra := by
  obtain ⟨_,i,j,_⟩ := (version ..).mp a
  obtain ⟨_,k,l,_⟩ := (version ..).mp b
  exact ⟨i.symm.trans k,j.trans l.symm⟩
theorem changeRisk (f g x) (a : consistent f (some x)=true) (h : f.terms.risk≠g.terms.risk) :
    consistent g (some x)=false := by
  cases e : consistent g (some x)
  · rfl
  exact False.elim (h (congrArg Agreement.risk (same f g x a e).1))



def run (v : Measure.Ceiling) (f : File) (p : Option Attachment) :=
  if consistent f p then some (assess v f) else none

theorem calculation (v f p g n) :
    (∃ rows, run v f p=some rows ∧ (g,some n) ∈ rows) ↔
    consistent f p=true ∧ accepted f=true ∧ Allocation f.rows g ∧
      ∃ m, Measure.methodOf v f.terms f.extra=some m ∧
        Measure.applyTo m (total .afterReturns g.covered)=some n := by
  cases e : consistent f p <;> simp [run,e,pay]

theorem excludes (v f p rows g n a b)
    (r : run v f p=some rows) (h : (g,n) ∈ rows)
    (s : a ∈ g.covered) (t : b ∈ g.rejected) : a.unit≠b.unit := by
  cases e : consistent f p <;> simp [run,e] at r
  subst rows
  exact noDouble v f g n h a b s t
end Dogma.Indemnify.Causes.Edition
