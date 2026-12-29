import Dogma.RenewalPackageTests
set_option autoImplicit false
namespace Dogma.Renewal.Supplement.Version.Ledger
open Security.Statement

def visible (t : Moment) (h : History) := h.paid.filter fun p => p.time.through t
def earlier (x : File) (f : Annex) (t : Moment) :=
  let es := visible t x.history
  let b := x.history.original.b
  if t.earlier f.main.effective && x.history.closed==Evidence.yes && Trace.ordered es &&
     es.all b.direct then
    some (balance b t es)
  else none

theorem separate (x f t y) (h : earlier x f t=some y) (v : Reading) :
    report v f t x=none ∧ t.earlier f.main.effective=true ∧
    Trace.Admissible (visible t x.history) ∧
    (∀ p ∈ visible t x.history,Qualifies x.history.original.b p ∧ p.time.through t=true) ∧
    y=balance x.history.original.b t (visible t x.history) := by
  simp [earlier,Trace.ordered_iff,List.all_eq_true,direct_iff,and_assoc] at h
  obtain ⟨q,_,b,c,rfl⟩ := h
  have u : f.main.effective.through t=false := by
    rw [←Bool.not_eq_true]
    simp only [Moment.through_iff,Moment.before_iff] at q ⊢
    omega
  exact ⟨by simp [report,u],q,b,fun p k => ⟨c p k,(List.mem_filter.mp k).2⟩,rfl⟩

theorem later (v) (f : Annex) (t x) (h : f.main.effective.through t=true) :
    report v f t x=report v f f.main.effective x ∧ earlier x f t=none := by
  have r : f.main.effective.through f.main.effective=true := by simp [Moment.through_iff]
  have p : t.earlier f.main.effective=false := by
    rw [←Bool.not_eq_true]
    simp only [Moment.through_iff,Moment.before_iff] at h ⊢
    omega
  constructor
  · simp only [report,result,applyTo,available,h,r]
  simp [earlier,p]

theorem stable (x y : File) (f t) (a : x.history.original=y.history.original)
    (b : x.history.closed=y.history.closed) (h : visible t x.history=visible t y.history) :
    earlier x f t=earlier y f t := by simp [earlier,a,b,h]

namespace Tests
open Version.Tests (paper correct)
open Security.Statement.Tests (history)
open Rent (paid)
def debt (t : Moment) (x := paper) := (earlier x correct t).map Account.openAmount
def laterEntry := {paper with history:=history [{paid with what:={paid.what with units:=25000}}]}
theorem cut :
    report .strict correct ⟨7,0⟩ paper=none ∧
    debt ⟨7,0⟩=some 100000 ∧ debt ⟨7,99⟩ laterEntry=some 100000 ∧
    debt ⟨8,0⟩=some 80000 ∧ debt ⟨8,0⟩ laterEntry=some 75000 ∧
    debt ⟨9,99⟩=some 80000 ∧ debt ⟨10,0⟩=none ∧
    (report .strict correct ⟨10,0⟩ paper).map Prod.snd=some .linked ∧
    report .strict correct ⟨10,0⟩ laterEntry=none ∧
    report .strict correct ⟨11,0⟩ paper=report .strict correct ⟨10,0⟩ paper := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Renewal.Supplement.Version.Ledger
