import Dogma.SecondaryReviewFacts
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.SecondLook
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)


set_option maxHeartbeats 56000000
set_option maxRecDepth 36000
namespace Trials

theorem repeated :
    (check .separate (otherFault false) letters askQ).reviewed.isSome=true ∧
    (check .separate (otherFault false) letters askQ).reviewed.map (fun t =>
      (t.1.book.planIssues,t.1.book.passes strict))=some ([issue],false) ∧
    display .separate (otherFault false) letters askQ =
      display .separate (priorCost (some false) (some true)) letters askQ ∧
    display .separate partFile letters demandQ=display .separate firstClaim letters demandQ ∧
    display .separate (samePay [demand 40] (some false)) letters demandQ=
      display .separate (samePay [] (some false)) letters demandQ := by
  repeat' first | apply And.intro | rfl

theorem independent :
    original (otherFault true)=some [issue] ∧ issues (otherFault true)=none ∧
    early (otherFault false)=some (40,.excluded) ∧
    issues (otherFault false)=some [issue] ∧
    notes (otherFault false) askQ=none ∧
    docs (otherFault false)=some [demand 100] ∧
    issues (priorCost (some false) none)=some [{issue with reason:=.unknown}] ∧
    early (priorCost (some false) (some true))=some (40,.excluded) ∧
    issues (priorCost (some false) (some true))=some [] ∧
    notes (priorCost (some false) (some true)) askQ=
      checked [demand 100] true 100 (some .repeatRegress) .retention ∧
    issues (docOffer held)=none ∧ (study .shared held letters askQ).2=none := by
  repeat' first | apply And.intro | rfl

theorem variants :
    notes firstClaim=checked [] false 0 none (.regular .unchosen) ∧
    notes partFile=checked [demand 40] false 0 none (.regular .unchosen) ∧
    notes noFile=checked [] false 100 (some .repeatRegress) (.regular .unproved) ∧
    notes paidWithPart=checked [demand 40] false 100 (some .repeatRegress) (.regular .partialFiling) ∧
    notes bothFiles=checked [demand 40,demand 60 20 32] false 100 (some .repeatRegress)
      (.regular .partialFiling) ∧
    notes plain=checked [demand 100] true 100 (some .repeatRegress) (.regular (.due 2 1 100 100)) ∧
    notes (samePay [] (some false))=checked [] false 100 (some .repeatRegress) .retention ∧
    notes (samePay [demand 40] (some false))=
      checked [demand 40] false 100 (some .repeatRegress) .retention ∧
    notes held=checked [demand 100] true 100 (some .repeatRegress) .retention := by
  repeat' first | apply And.intro | rfl

theorem joined :
    notes mix mixQ=some [some [[
      ([demand 100],true,100,some .repeatRegress,.retention),
      ([demand 60 25 32],true,60,some .repeatRegress,.regular (.due 2 1 60 43))]]] ∧
    notes (samePay [demand 0] (some false))=none ∧
    notes (samePay [demand 101] (some false))=none ∧
    notes (samePay [demand 100 20 40] (some false))=none ∧
    notes (samePay [⟨931,⟨20,1,30,4,3,40⟩⟩] (some false))=none ∧
    notes (samePay [⟨931,⟨20,1,30,3,2,40⟩⟩] (some false))=none ∧
    notes (build (one++reg) [debit 40] [demand 100] [] (some false))=none ∧
    notes (build (one++reg) [debit 40,debit 50,debit 40] [demand 100] [] (some false))=none := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.SecondLook
