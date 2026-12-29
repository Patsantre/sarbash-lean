import Dogma.OffsetExpiryTests
import Dogma.FailedDebtorTests
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Plural.Against

theorem Project.sentFirst {p : Project} {u v last a t es r}
    (h : p.assess u v last a t es=some r) :
    ∀ k, a.said.what.received=some k → a.said.time.through k=true := by
  obtain ⟨_,_,used⟩ := Option.bind_eq_some.mp h
  exact (mail_iff ..).mp ((Assess.read_iff ..).mp used).1

theorem actualDate (u v last a t es r) (h : Assess.read u v last a t es=some r) :
    let j := (Assess.dated v (net a t es) last).notice
    j.time=a.said.time ∧
    (v=.receipt → j=a.said) ∧ (v=.dispatch → j.what.received=some a.said.time) ∧
    (∀ k, a.said.what.received=some k → a.said.time.through k=true) := by
  have w := ((Assess.read_iff ..).mp h).1
  have u1 := (mail_iff ..).mp w
  have eqn : (Assess.dated v (net a t es) last).notice=letter v a := by
    cases s : a.speaker <;> simp only [Assess.dated,net,s] <;> rfl
  dsimp only
  rw [eqn]
  refine ⟨?_,?_,?_,u1⟩
  · cases v <;> simp [letter,w]
  · rintro rfl; rfl
  · rintro rfl; simp [letter,w]

namespace Trials
def sequence (v : View) (k : Option Moment) :=
  let a := demandCase .borrower (some ⟨3,2⟩)
  let b := change a {a.said.what with received:=k}
  (hired.assess .author v none b cut []).map Accounts.used

theorem impossible :
    sequence .dispatch (some ⟨2,0⟩)=none ∧ sequence .receipt (some ⟨2,0⟩)=none ∧
    sequence .dispatch (some ⟨3,0⟩)=none ∧ sequence .receipt (some ⟨3,0⟩)=none ∧
    sequence .dispatch (some prior)=some 1200 ∧ sequence .receipt (some prior)=some 1200 ∧
    sequence .dispatch (some cut)=some 1200 ∧ sequence .receipt (some cut)=some 0 ∧
    sequence .dispatch none=some 1200 ∧ sequence .receipt none=some 0 := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Plural.Against

namespace Dogma.Plural.ShareBack.Trials
open Pair (wire)
theorem inclusive :
    projected [wire 6 12 10 100]=some (400,300,150,550,⟨0,550,0⟩) ∧
    projected [wire 7 12 10 100]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.ShareBack.Trials
