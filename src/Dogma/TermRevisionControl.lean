import Dogma.TermRevisionTests

set_option autoImplicit false
namespace Dogma.Unilateral.TermRevision
open Fees.Terms

theorem differentReading {x u v s y}
    (h : (evaluate u s x).revised=some y) (n : (evaluate v s x).revised≠some y) :
    ¬Within v x.p.limits x.p.current x.letter.edit ∧
    y.days ≠ x.p.current.days ∧
    InRange u x.p.limits x.p.current y.days ∧
    ¬InRange v x.p.limits x.p.current y.days := by
  obtain ⟨m,k,f,e⟩ := (revision_iff ..).mp h
  obtain ⟨a,b,c,d,g,w⟩ := m
  have no : ¬Within v x.p.limits x.p.current x.letter.edit :=
    fun i => n ((revision_iff ..).mpr ⟨⟨a,b,c,d,g,i⟩,k,f,e⟩)
  refine ⟨no,?_⟩
  rw [e,File.next]
  cases l : x.letter.edit with
  | term z =>
    rw [l,Within] at w no
    exact ⟨w.2.1,w,no⟩
  | condition p =>
    rw [l,Within] at w no
    contradiction
  | both z p =>
    rw [l,Within] at w no
    exact ⟨w.2.1.2.1,w.2.1,fun hit => no ⟨w.1,hit,w.2.2⟩⟩

theorem singleEffect {x u v s r y z} (h : (evaluate u s x).revised=some y)
    (g : (evaluate v r x).revised=some z) : y=z :=
  ((revision_iff ..).mp h).2.2.2.trans ((revision_iff ..).mp g).2.2.2.symm

theorem onlyCondition (x v u s) (j : ∃ k, x.letter.edit=.condition k) :
    (evaluate v s x).revised=(evaluate u s x).revised := by
  obtain ⟨k,b⟩ := j
  have same (a d y) (h : (evaluate a s x).revised=some y) :
      (evaluate d s x).revised=some y := by
    apply Classical.byContradiction
    intro bad
    have ne := (differentReading h bad).2.1
    have e := ((revision_iff ..).mp h).2.2.2
    simp [e,File.next,b,replace] at ne
  cases h : (evaluate v s x).revised with
  | some y => exact (same _ u _ h).symm
  | none =>
    cases g : (evaluate u s x).revised with
    | none => rfl
    | some z => rw [same _ v _ g] at h; contradiction

namespace Control
open Tests
def swap (p : Pact) :=
  file {p with limits:=⟨.none,[some 88],false⟩} (.condition (some 88))

theorem opposite :
    (evaluate .shift .quotation (period (.band 1 3) 12)).revised=changed ∧
    (review (period (.band 1 3) 12)).revised=none ∧
    (evaluate .shift .quotation (period (.band 11 13) 12)).revised=none ∧
    (review (period (.band 11 13) 12)).revised=changed ∧
    (review (swap base)).revised=some ⟨10,some 88⟩ ∧
    (review (swap prepay)).revised=none := by
  repeat' first | apply And.intro | rfl

end Control
end Dogma.Unilateral.TermRevision
