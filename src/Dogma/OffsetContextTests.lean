import Dogma.OffsetContext
import Dogma.OffsetEitherTests
import Dogma.ProjectLocalTests
import Dogma.AssignmentLocalTests
set_option autoImplicit false
set_option maxHeartbeats 9800000
set_option maxRecDepth 42000
namespace Dogma.Offset.LocalKey.Context.Tests
open Either.Tests (f)

def supplied (d : Deal) :=
  let y := f true 11 0 21
  {y with d:={y.d with active:={y.d.active with b:={y.d.active.b with deal:=d}}}}

def runFor (d : Deal) (xs : List Ref) (g := Evidence.yes) (other : Option Deal := none) :=
  hear xs g {} (supplied d) other ⟨3,2⟩
def only23 : List Ref := [(17,20),(23,21)]
def both : List Ref := (41,21)::only23

theorem choice :
    runFor 23 only23=.ok (some ⟨0,5,0,11⟩) ∧ runFor 41 only23=.error (.file .wrong) ∧
    runFor 23 both=.error (.context .ambiguous) ∧ runFor 41 both=.error (.context .ambiguous) ∧
    runFor 23 only23 .unknown=.error (.context .incomplete) ∧
    runFor 23 []=.error (.context .absentPassive) ∧
    runFor 23 both .yes (some 23)=.ok (some ⟨0,5,0,11⟩) ∧
    runFor 41 both .yes (some 23)=.error (.file .wrong) ∧
    runFor 41 both .yes (some 41)=.ok (some ⟨0,5,0,11⟩) := by
  repeat' first | apply And.intro | rfl

theorem conflict :
    runFor 41 only23 .conflict (some 41)=.error (.context .inconsistent) ∧
    runFor 41 both .conflict (some 41)=.error (.context .inconsistent) ∧
    runFor 23 only23 .conflict=.error (.context .inconsistent) ∧
    runFor 41 only23 .yes (some 41)=.error (.context .absentActive) ∧
    runFor 23 only23 .yes (some 41)=.error (.context .absentActive) ∧
    runFor 41 [(41,21)] .yes (some 41)=.error (.context .absentPassive) ∧
    runFor 41 [(17,20)]=.error (.context .absentActive) ∧
    runFor 41 only23 .unknown (some 41)=.ok (some ⟨0,5,0,11⟩) ∧
    runFor 41 only23 .no (some 41)=.ok (some ⟨0,5,0,11⟩) ∧
    resolve [(17,20)] .yes ⟨(f true).d.notice,some 17⟩=.error .repeated := by
  repeat' first | apply And.intro | rfl

section
open Plural.Against.Timeline.Specific
open Plural.Against.Timeline.Specific.Tests (right figure)
def byWork (q : Folder) (xs : List Ref) := applyTo xs .yes (document q) fun r => figure {q with other:=r.other}
theorem works :
    byWork (Plural.Against.Timeline.Specific.Tests.same .borrower 9 4 none) [(17,7),(19,9)]=right ∧
    byWork (Plural.Against.Timeline.Specific.Tests.same .lender 9 4 none) [(17,7),(19,9)]=right ∧
    byWork (Plural.Against.Timeline.Specific.Tests.same .borrower 9 7 none) [(17,7),(19,9)]=right ∧
    byWork (Plural.Against.Timeline.Specific.Tests.same .lender 9 7 none) [(17,7),(19,9)]=right ∧
    byWork (Plural.Against.Timeline.Specific.Tests.same .borrower 7 4 none) [(17,7),(19,7)]=right ∧
    byWork (Plural.Against.Timeline.Specific.Tests.same .borrower 9 4 none) [(17,7),(18,9),(19,9)]=none ∧
    byWork (Plural.Against.Timeline.Specific.Tests.same .borrower 9 4 (some 19)) [(17,7),(18,9)]=none := by
  repeat' first | apply And.intro | rfl
end

section
open Triangle.ByAssignment.Current.Papers.Trials (base yes)
open Triangle.ByAssignment.Current.Papers.Local.Tests (paper balancesOf)
theorem assigned :
    applyTo [(17,7),(18,9)] .yes (paper 40 9 none) (balancesOf base)=yes ∧
    applyTo [(17,7),(18,9),(19,9)] .yes (paper 40 9 none) (balancesOf base)=none ∧
    applyTo [(17,7),(18,9)] .unknown (paper 40 9 none) (balancesOf base)=none ∧
    applyTo [(17,7),(15,9)] .yes (paper 40 9 (some 18)) (balancesOf base)=none := by
  repeat' first | apply And.intro | rfl
end
end Dogma.Offset.LocalKey.Context.Tests
