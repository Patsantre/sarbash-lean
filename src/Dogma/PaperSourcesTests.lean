import Dogma.PaperSourcesDecision
import Dogma.PaperDeadlineTests
set_option autoImplicit false

namespace Dogma.Personal.Papers.Listing.Sources
open Transfer Exceptions
open Transfer.Collateral (Case)

theorem actsAlone (a) (b : Case) (r : Exceptions.Reading) (v f es)
    (public : ∀ x ∈ b.clauses, x.source = .statute ∨ x.source = .otherAct) :
    report a {b with reading := r} v f es = report a b v f es := by
  have point (q x) (m : x ∈ b.clauses) :
      inScope a {b with reading := r} q x = inScope a b q x := by
    unfold inScope
    rcases public x m with p | p <;> rw [p] <;> rfl
  have safe (q) : retain a {b with reading := r} q = retain a b q := by
    have eq (x : Clause → Bool) :
        (b.clauses.any (fun u => inScope a {b with reading := r} q u && x u)) =
        (b.clauses.any (fun u => inScope a b q u && x u)) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      exact ⟨fun ⟨u,m,p⟩ => ⟨u,m,by rw [← point q u m]; exact p⟩,
        fun ⟨u,m,p⟩ => ⟨u,m,by rw [point q u m]; exact p⟩⟩
    simp only [retain,active,openQuestion,Bool.and_assoc,eq]
  simp only [report,succeeds,resolve,safe]
  rfl

namespace Trials
open Listing.Tests (b all first second a d)
open Delay.Tests (how keep)
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
def externalAct (q : Issue) := {pd q with source := .otherAct}
def test (a : Acts) (r : Exceptions.Reading) (xs : List Clause) (es : List Visit := []) :=
  (report a {b with reading := r,clauses := xs} .quotation all es).map Prod.snd

theorem independentPair :
    how .literal (externalAct .documents) = some .changed ∧
    how .exposition (externalAct .documents) = keep ∧
    test .withActs .literal [externalAct .documents] = some .changed ∧
    test .withActs .exposition [externalAct .documents] = some .changed ∧
    test .withActs .interPartes [externalAct .documents] = some .changed ∧
    test .statutesOnly .exposition [externalAct .documents] = keep ∧
    test .statutesOnly .exposition [{pd .documents with source := .statute}] = some .changed ∧
    test .withActs .exposition [pd .documents] = keep ∧
    test .withActs .literal [pd .documents] = some .changed ∧
    test .withActs .exposition [kp .documents] = some .changed ∧
    test .withActs .literal [kp .documents] = keep ∧
    test .withActs .literal [{pd .documents with source := .relations 0 2}] = some .changed ∧
    test .withActs .exposition [{pd .documents with source := .relations 0 2}] = keep := by
  repeat' first | apply And.intro | rfl

theorem differentFacts :
    test .statutesOnly .exposition [externalAct .documents] [Listing.Tests.a] = some (.remaining [second]) ∧
    test .statutesOnly .exposition [externalAct .documents] [Listing.Tests.a,d] = some (.remaining []) ∧
    test .withActs .exposition [externalAct .documents] [Listing.Tests.a,d] = some .changed ∧
    test .withActs .exposition [{externalAct .documents with effective := .unknown}] =
      some .openFacts ∧
    test .withActs .exposition [{externalAct .documents with effective := .no}] = keep ∧
    test .withActs .exposition [{externalAct .documents with target := 101}] = keep ∧
    test .withActs .exposition [externalAct .documents,{kp .documents with suppress := false}] =
      some .openFacts ∧
    test .withActs .exposition [externalAct .title,externalAct .documents] = none ∧
    test .statutesOnly .exposition [externalAct .title,externalAct .documents] = keep := by
  repeat' first | apply And.intro | rfl

theorem noSplice (w : Acts) :
    test w .exposition [externalAct .title,externalAct .documents] ≠ some .changed := by
  cases w <;> intro h <;> cases h
end Trials

end Dogma.Personal.Papers.Listing.Sources
