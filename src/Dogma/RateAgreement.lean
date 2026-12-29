import Dogma.CompoundTests
set_option autoImplicit false
namespace Dogma.Overdue.Review



theorem common (v a s j x) (p : x<a.bill.agreedTotal) :
    evaluate v a s .unresolved j=.award x ↔
    evaluate v a s .simple j=.award x ∧ evaluate v a s .keepMethod j=.award x := by
  simp only [lower _ _ _ _ _ _ p,high,Nat.max_le]
  constructor
  · rintro ⟨u,b,m,y,l,h⟩
    exact ⟨⟨u,b,m,y,l⟩,u,b,m,y,h⟩
  · rintro ⟨⟨u,b,m,y,l⟩,_,_,_,_,h⟩
    exact ⟨u,b,m,y,l,h⟩

theorem apart (a x) :
    assessLower .unresolved a x=.pending ↔
      (usual a≤x ∧ x<alternate a) ∨ (alternate a≤x ∧ x<usual a) := by
  by_cases eq : max a.untouched a.ordinary=max a.untouched a.adjusted <;>
    simp [assessLower,minimum,usual,alternate,high,eq] <;>
    (repeat' split) <;> simp_all <;> omega

theorem tooLow (a x k h) :
    assessLower .unresolved a x=.belowBoth k h ↔
      usual a≠alternate a ∧ k=min (usual a) (alternate a) ∧
      h=max (usual a) (alternate a) ∧ x<k := by
  by_cases eq : max a.untouched a.ordinary=max a.untouched a.adjusted <;>
    simp [assessLower,minimum,usual,alternate,high,eq] <;>
    (repeat' split) <;> simp_all <;> omega

theorem requiresMoney (v a s f j x) (h : evaluate v a s f j=.award x) :
    (∃ k, a.event.obligation.object=.money k) ∧
    a.event.obligation.debtor≠a.event.obligation.creditor ∧
    a.bill.untouched≤a.bill.agreedTotal := by
  have g : valid a s j=true := by
    cases k : valid a s j <;> simp [evaluate,k] at h ⊢
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,moneyDue] at g
  obtain ⟨⟨⟨⟨⟨⟨⟨o,_,_,d,_⟩,p⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := g
  exact ⟨o,d,p⟩

namespace Trials
open Overlap.Trials (t)
def replace (b : Bond) :=
  let e := {t with obligation:=b}
  look {plain with event:=e} seen
    {decree 5 with event:=e,motion:=some {request with event:=e,applicant:=b.debtor}}

theorem several :
    changed.bill.agreedTotal=44 ∧ minimum .unresolved changed.bill=none ∧
    assess changed .unresolved 21=.award 21 ∧ assess changed .unresolved 20=.pending ∧
    assess changed .unresolved 19=.belowBoth 20 21 ∧
    assess changed .unresolved 45=.invalid ∧ assess changed .unresolved 44=.award 44 ∧
    replace t.obligation=.award 5 ∧ replace {t.obligation with object:=.thing 9}=.invalid ∧
    replace {t.obligation with creditor:=t.obligation.debtor}=.invalid ∧
    replace {t.obligation with units:=0}=.invalid ∧
    replace {t.obligation with conduct:=.abstain}=.invalid ∧
    assess {plain with bill:={plain.bill with untouched:=10}} .unresolved 9=.invalid := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Overdue.Review
