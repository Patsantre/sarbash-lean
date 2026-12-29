import Dogma.SignatureUseChange
import Dogma.DraftInterestTests

set_option autoImplicit false

namespace Dogma.Faith.Negotiations.SignatureUse.Tests
open Interest (File Use Entered)
open Interest.Tests (page agreed laterUse innocent)
open TextTrials (words press used quiet attemptOnly text8)
open Trial (proposal entry)



def withUse (y : Use) : File := {page with reading := some y}
def noGain := withUse {laterUse with ownAdvantage := .no}
def noEntry := {page with accepted := none}
def simultaneous := withUse {laterUse with act := {press with time := ⟨4,3⟩}}
def changeAct (a : Item ReadingAct) := withUse {laterUse with act := a}

def hit : Outcome := ⟨true, used, true⟩
def idle : Outcome := ⟨false, quiet, false⟩
def unbound : Outcome := ⟨false, attemptOnly, false⟩
def single (d : Findings) (r : Bool) (v : Outcome) : Option (List Row) :=
  some [⟨true, d, r, [v]⟩]

theorem ownAdvantage :
    setGain page false = noGain ∧ setGain page true = page ∧
    evaluate page = single used true hit ∧
    evaluate noGain = single used true idle ∧
    evaluate {page with reading := none} = single quiet false idle ∧
    evaluate noEntry = single used false unbound ∧
    evaluate {page with log := [proposal, Trial.signed 8]} = single used false unbound ∧
    evaluate {page with log := [proposal]} = single attemptOnly false unbound := by
  repeat' first | apply And.intro | rfl

theorem editions :
    evaluate {page with accepted := some {agreed with text := 9}} = single used false unbound ∧
    evaluate (changeAct {press with what := {press.what with version := 9}}) =
      single quiet false idle ∧
    evaluate {page with log := [proposal, Trial.signed 9, agreed.close]} =
      single attemptOnly false unbound ∧
    evaluate {page with accepted := some {agreed with signedId := 3}} =
      single used false unbound ∧
    evaluate {page with accepted := some {agreed with offeredId := 2}} =
      single used false unbound := by
  repeat' first | apply And.intro | rfl



def timed (n : Nat) : File :=
  let close := {agreed.close with time := ⟨4,4⟩}
  {changeAct {press with time := ⟨4,n⟩} with
    log := [proposal, Trial.signed 8, close], accepted := some {agreed with close := close}}

theorem timing :
    evaluate simultaneous = single used false idle ∧
    evaluate (timed 2) = single quiet false idle ∧
    evaluate (timed 3) = single used false idle ∧
    evaluate (timed 4) = single used false idle ∧
    evaluate (timed 5) = single used true hit ∧
    evaluate {page with cut := ⟨4,1⟩} = single attemptOnly false unbound ∧
    evaluate {page with cut := ⟨4,2⟩} = single quiet false unbound ∧
    evaluate {page with cut := ⟨4,3⟩} = single quiet false idle ∧
    evaluate {page with cut := ⟨4,5⟩} = single used true hit ∧
    evaluate {page with log := text8 ++ [entry 12 .contract, entry 12 .contract]} =
      single used true hit := by
  repeat' first | apply And.intro | rfl

theorem links :
    evaluate (withUse {laterUse with closeId := 4}) = single used false idle ∧
    evaluate (changeAct {press with uid := 1}) = single used false idle ∧
    evaluate (changeAct {press with deal := 8}) = single quiet false idle ∧
    evaluate (changeAct {press with what := {press.what with writer := 20}}) =
      single quiet false idle ∧
    evaluate (changeAct {press with what := {press.what with other := 21}}) =
      single quiet false idle ∧
    evaluate (changeAct {press with what := {press.what with notice := 2}}) =
      single quiet false idle ∧
    evaluate {page with log := text8 ++ [{entry 6 .talks with time := ⟨4,5⟩}]} =
      single used false idle := by
  repeat' first | apply And.intro | rfl

def simultaneousSigning : File :=
  let close := {agreed.close with time := ⟨4,2⟩}
  {page with
    log := [proposal, Trial.signed 8, close],
    accepted := some {agreed with close := close}}

theorem evidence :
    evaluate simultaneousSigning = none ∧
    evaluate {page with clause := {words with notice := 2}} = none ∧
    evaluate {page with clause := {words with intention := .conflict}} = some [] ∧
    evaluate (withUse {laterUse with ownAdvantage := .unknown}) =
      some [⟨true, used, true, [idle, hit]⟩] ∧
    evaluate (withUse {laterUse with ownAdvantage := .conflict}) =
      some [⟨true, used, true, []⟩] ∧
    evaluate {noEntry with reading := some {laterUse with ownAdvantage := .conflict}} =
      single used false unbound := by
  repeat' first | apply And.intro | rfl

def plain : Findings := ⟨false,true,false,false⟩
def broad : Findings := ⟨false,true,false,true⟩
def unsure : File := {page with clause := {words with intention := .unknown}}

theorem readings :
    evaluate innocent true = some [⟨false, plain, true, [⟨true, plain, false⟩]⟩] ∧
    evaluate innocent false = some [⟨false, broad, true, [⟨true, broad, true⟩]⟩] ∧
    evaluate {page with clause := {words with ambiguous := false}} false =
      some [⟨true, plain, true, [⟨true, plain, false⟩]⟩] ∧
    evaluate unsure =
      some [⟨false, plain, true, [⟨true, plain, false⟩]⟩, ⟨true, used, true, [hit]⟩] := by
  repeat' first | apply And.intro | rfl



theorem reversals :
    (Signed noEntry ∧ ¬ Entered noEntry) ∧
    (Cited simultaneous ∧ Entered simultaneous ∧ ¬ Realized simultaneous) ∧
    (Realized noGain ∧ ¬ Allowed noGain true) := by
  simp only [← signed_iff, ← Interest.contract_iff, ← cited_iff, ← realized_iff, ← advantage_iff]
  decide


theorem incompatible :
    (∃ xs, decideText writer unsure.c unsure.cut (Interest.seen unsure) unsure.offer
        unsure.clause (acts unsure) = some xs ∧ used ∈ xs) ∧
    Interest.Possible unsure true plain ∧
    ¬ ∃ h r v, Together unsure true h used r v ∧ v.accepted = plain := by
  refine ⟨⟨[plain, used], rfl, by decide⟩, ⟨[plain, used], rfl, by decide⟩, ?_⟩
  rintro ⟨h, r, v, t, eq⟩
  have bad := same_trap t
  rw [eq] at bad
  exact Bool.noConfusion bad

end Dogma.Faith.Negotiations.SignatureUse.Tests
