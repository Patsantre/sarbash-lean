import Dogma.JoinedInquiryFields
import Dogma.JoinedCaseTests

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 17500000

namespace Dogma.Public.Casebook.Inquiry.Trial
open Joined Joined.Payments Backstop.Tests
open Casebook.Tests (source withPlea repeated two)

def debt : Demand := (.debt,some 40)
def setoff : Demand := (.setoff,some 35)
def byClaim : Demand := (.protectedClaim,some 32)
def atEnd : Demand := (.cover,some 25)
def unknown : Demand := (.collectClaim,none)
def zero : Demand := (.collectClaim,some 0)
def possiblePlan := withPlea Backstop.Tests.possible

theorem joint :
    status source [debt,setoff]=.necessary ∧
    status source [debt,setoff,byClaim]=.possible ∧
    status source [debt,setoff,atEnd]=.possible ∧
    status source [debt,setoff,byClaim,atEnd]=.impossible ∧
    status source [debt,byClaim,byClaim]=.possible ∧
    status source [debt,(.debt,some 41)]=.impossible ∧
    status possiblePlan [setoff]=.possible ∧
    status possiblePlan [(.debt,some 75),(.setoff,some 0)]=.possible ∧
    status possiblePlan [(.debt,some 75),setoff]=.impossible := by
  repeat' first | apply And.intro | rfl

theorem separate :
    status ⟨small,none⟩ []=.necessary ∧
    status ⟨small,none⟩ [unknown]=.necessary ∧
    status ⟨small,none⟩ [zero]=.impossible ∧
    status ⟨small,over small⟩ [unknown]=.impossible ∧
    status ⟨small,over small⟩ [zero]=.necessary ∧
    status ⟨small,wrong small⟩ [unknown]=.necessary ∧
    status source [unknown]=.impossible ∧
    status source [(.debt,none)]=.impossible ∧
    status (withPlea repeated) []=.noHistory ∧
    status (withPlea repeated) [zero]=.noHistory ∧
    status (withPlea two) [(.debt,some 26)]=.necessary := by
  repeat' first | apply And.intro | rfl

theorem cannotInfer :
    ¬ ∀ f : File, ∀ d e, Fits f [d] true → Fits f [e] true → Fits f [d,e] true := by
  intro merge
  have left := ((status_iff ..).mp joint.2.1).1
  have right := ((status_iff ..).mp joint.2.2.1).1
  have bad := ((status_iff ..).mp joint.2.2.2.1).1
  obtain ⟨z,x,a⟩ := left
  obtain ⟨w,y,b⟩ := right
  have zz := a.mpr rfl
  have ww := b.mpr rfl
  have take : Fits source [byClaim,atEnd] true := by
    apply merge
    · exact ⟨z,x,⟨fun _ => rfl,fun _ => subset (by intro p h; simp at h;subst p;simp) z zz⟩⟩
    · exact ⟨w,y,⟨fun _ => rfl,fun _ => subset (by intro p h; simp at h;subst p;simp) w ww⟩⟩
  obtain ⟨j,v,m⟩ := take
  have common := ((needed ..).mp joint.1).2 j v
  apply bad
  refine ⟨j,v,⟨fun _ => rfl,fun _ d h => ?_⟩⟩
  simp at h
  rcases h with h|h|h|h <;> subst d
  · exact common _ (by simp)
  · exact common _ (by simp)
  · exact (m.mpr rfl) _ (by simp)
  · exact (m.mpr rfl) _ (by simp)
end Dogma.Public.Casebook.Inquiry.Trial
