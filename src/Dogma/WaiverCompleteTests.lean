import Dogma.WaiverComplete
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4400000
namespace Dogma.Mercy.WaiverPaths.Inclusive.Tests
open Dogma.Mercy.WaiverPaths.Tests (debt pact pos cut pay cert doc)
def terms (n : Nat) : Milestones.Terms :=
  ⟨debt,{pact with remission:=n},40,pos 3,[doc]⟩
def form (xs : Rows) (n := 90) : File :=
  ⟨⟨terms n,terms n,[],xs,.yes⟩,.either,.either⟩
def see (xs : Rows) := assess (form xs) cut

theorem eitherEvent :
    account (form [cert 2]) cut = none ∧
    see [] = some (none,⟨0,0,90,0⟩) ∧
    see [pay 39 1] = some (none,⟨0,39,51,0⟩) ∧
    see [pay 40 1] = some (some (pos 1),⟨50,40,0,0⟩) ∧
    see [cert 2] = some (some (pos 2),⟨90,0,0,0⟩) ∧
    see [pay 39 1,cert 2] = some (some (pos 2),⟨51,39,0,0⟩) ∧
    see [pay 90 1,cert 2] = some (some (pos 1),⟨0,90,0,0⟩) := by
  repeat' first | apply And.intro | rfl

theorem timing :
    see [pay 39 1,cert 2,pay 22 3] = some (some (pos 2),⟨51,39,0,22⟩) ∧
    see [pay 39 1,cert 2,pay 22 2] = some (some (pos 2),⟨29,61,0,0⟩) ∧
    see [pay 39 1,pay 22 2,cert 2] = see [pay 39 1,cert 2,pay 22 2] ∧
    see [pay 39 1,cert 4] = some (none,⟨0,39,51,0⟩) ∧
    see [pay 39 1,cert 2,cert 3] = see [pay 39 1,cert 2] := by
  repeat' first | apply And.intro | rfl

theorem limits :
    assess (form [cert 2] 89) cut = some (some (pos 2),⟨89,0,1,0⟩) ∧
    assess (form [cert 2] 91) cut = none ∧
    assess {form [cert 2] with accepted := terms 89} cut = some (none,⟨0,0,90,0⟩) ∧
    assess {form [cert 2] with acceptedLink := .together} cut = some (none,⟨0,0,90,0⟩) ∧
    assess {form [cert 2] with proposedLink := .together, acceptedLink := .together} cut =
      some (none,⟨0,0,90,0⟩) ∧
    see [cert 2,cert 2] = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Mercy.WaiverPaths.Inclusive.Tests
