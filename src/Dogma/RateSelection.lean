import Dogma.CreditPriceTests


set_option autoImplicit false
namespace Dogma.Interest.Deferred

inductive Figures where
  | omitted | stated (value : Nat) | notKnown
  deriving Repr, DecidableEq

def basis : Figures → Rate
  | .omitted => .refinancing
  | .stated r => .agreed r
  | .notKnown => .unclear

def forDay (w : Figures) (xs : List RateSpan) := rate (rates xs) (basis w)

theorem useRate (w xs d k) :
    forDay w xs d=some k ↔ w=.stated k ∨
      (w=.omitted ∧ ∃ x, xs.filter (fun r =>
        r.kind==.refinancing && decide (r.since≤d ∧ d<r.before))=[x] ∧ x.value=k) := by
  cases w <;> simp [forDay,basis,rate,chosen]

theorem everyDay {p r d n z} (h : InterestDue p r d n z) (q : Nat)
    (a : d≤q) (b : q<d+n) : ∃ x, One p r q x := by
  induction h with
  | empty => omega
  | @next d n x _ t _ ih =>
    by_cases e : d=q
    · subst q; exact ⟨x,t⟩
    exact ih (by omega) (by omega)

theorem statutory {p xs d n z} (h : accrue p (forDay .omitted xs) d n=some z)
    (q u : Nat) (a : d≤q) (b : q<d+n) (atDay : p q=some u) (pos : 0<u) :
    ∃ x, xs.filter (fun r =>
        r.kind==.refinancing && decide (r.since≤q ∧ q<r.before))=[x] ∧
        dayCharge p (forDay .omitted xs) q=some (u*x.value) := by
  obtain ⟨v,ok⟩ := everyDay ((accrue_iff ..).mp h) q a b
  rcases ok with ⟨w,_⟩|⟨c,k,e,g,r,rfl⟩
  · rw [atDay] at w; simp [Nat.ne_of_gt pos] at w
  have eq := Option.some.inj (atDay.symm.trans e)
  subst c
  obtain _|⟨_,x,f,rfl⟩ := (useRate ..).mp r
  · contradiction
  exact ⟨x,f,(day_iff ..).mpr (Or.inr ⟨u,x.value,atDay,g,r,rfl⟩)⟩

def run (s : Story) (w : Figures) :=
  if s.project.percentage==basis w then estimate s .citation .received else none

theorem days {s k z} (h : run s .omitted=some (k,z)) (q u : Nat)
    (a : s.delivery.time.day≤q) (b : q<k)
    (balance : PricePeriod.principal (file s) q=some u) (pos : 0<u) :
    ∃ x, s.table.filter (fun r =>
        r.kind==.refinancing && decide (r.since≤q ∧ q<r.before))=[x] ∧
        dayCharge (PricePeriod.principal (file s)) (forDay .omitted s.table) q=some (u*x.value) := by
  unfold run at h
  split at h
  · rename_i m
    obtain ⟨_,_,_,due⟩ := (calculated ..).mp h
    rw [(beq_iff_eq ..).mp m] at due
    exact statutory ((accrue_iff ..).mpr due) q u a (by simp [fromDay]; omega) balance pos
  contradiction

namespace Tests
theorem sources :
    run part .omitted=some (8,760) ∧ run part .notKnown=none ∧
    run part (.stated 1)=none ∧ run (edit part signed) .omitted=none ∧
    run (edit part signed) (.stated 3)=some (8,1740) ∧
    forDay .omitted [early,late] 4=some 1 ∧ forDay .omitted [early,late] 5=some 2 ∧
    forDay .omitted [early,late] 8=none ∧
    forDay .omitted [early,{late with since:=4}] 4=none ∧
    forDay .omitted [early,{late with kind:=.lending}] 5=none ∧
    forDay .notKnown [early,late] 5=none ∧ forDay (.stated 0) [early,late] 5=some 0 := by
  repeat' first | apply And.intro | rfl
end Tests

end Dogma.Interest.Deferred
