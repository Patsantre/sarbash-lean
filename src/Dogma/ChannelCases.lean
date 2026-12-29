import Dogma.ChannelFacts
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 15000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)


set_option maxHeartbeats 65000000
set_option maxRecDepth 41000
namespace Tests

theorem reproduce :
    docket openCost 101 (sentHole silent)=.ok ⟨namedDuty,.unknown,.missed⟩ ∧
    (examine openCost (sentHole silent) q).1.2 =
      .ok (⟨namedDuty,.unknown,.missed⟩,.error .partialRecord) ∧
    (examine paid (sentHole delayed) q).1.2 =
      .ok (⟨namedDuty,.unknown,.missed⟩,.error .partialRecord) ∧
    (examine openCost (gotHole silent) blankDispatch).1.2 =
      .ok (⟨namedDuty,.missed,.unknown⟩,.error .partialRecord) ∧
    paths openCost (sentHole silent)=some [both100] ∧
    paths openCost (gotHole silent) blankDispatch=some [both100] ∧
    paths openCost (sentHole silent) (askFor .receipt1238 .both .delivery .causal)=some [both100] ∧
    paths openCost (sentHole silent) (askFor .receipt1238 .both .delivery .unaware)=some [both100] := by
  repeat' first | apply And.intro | rfl

theorem added :
    version openCost (sentHole silent)=version openCost posted ∧
    paths openCost (sentHole posted)=some [both100] ∧
    paths openCost (gotHole posted) blankDispatch=some [blocked100] ∧
    paths openCost (sentHole (packet [firstGood]))=some [blocked100] ∧
    paths openCost (sentHole (packet [firstGood])) (askFor .receipt1238 .atExpense)=some [(false,[.refund,.repeatRegress],[(102,100,true,true)])] := by
  repeat' first | apply And.intro | rfl

theorem limits :
    (examine openCost (gotHole posted) (dispatch .unaware)).2 =
      .ok (⟨namedDuty,.performed,.unknown⟩,.error .partialRecord) ∧
    (examine openCost (gotHole posted) (dispatch .causal)).2 =
      .ok (⟨namedDuty,.performed,.unknown⟩,.error .partialRecord) ∧
    paths openCost (gotHole silent)=none ∧
    paths openCost (sentHole silent) blankDispatch=none ∧
    paths openCost conflicted=none ∧
    paths openCost noDispatch=none ∧
    paths openCost unknownEnd=none ∧
    (examine openCost (sentHole (packet [{letter with debt:=74}])) q).2=.error .papers ∧
    (examine openCost (sentHole (packet [wrongRecipient])) q).2=.error .papers ∧
    (examine openCost (sentHole (packet [notice 9 13 .yes .yes])) q).2=.error .papers ∧
    (examine openCost (sentHole (packet [notice 10 13 .yes .yes])) q).2=.error .notCurrent ∧
    (examine openCost (sentHole (packet [notice 11 12 .yes .yes])) q).2=.error .notCurrent := by
  repeat' first | apply And.intro | rfl

theorem balance :
    paths paid (sentHole delayed)=some [(true,[.repeatRegress],[(102,100,true,true)])] ∧
    result partPaid (sentHole delayed)=some [[(.partialReceipt 40 100,40,40)]] ∧
    result paid (sentHole delayed)=some [[(.due 22 11 100 100,100,100)]] ∧
    result (restored 35) (sentHole delayed)=some [[(.due 22 11 100 65,100,100)]] ∧
    result endCash (sentHole delayed)=some [[(.due 22 11 100 0,100,100)]] ∧
    available paid (sentHole delayed) .repeatRegress=some true ∧
    available paid (sentHole delayed) .refund=some false := by
  repeat' first | apply And.intro | rfl

def absent := (true,([] : List Path),[(102,100,false,false)])
theorem factsMatter :
    paths (opp none) (sentHole silent)=some [absent,both100] ∧
    paths (opp (some false)) (sentHole silent)=some [absent] ∧
    available (opp none) (sentHole silent) .refund=some false ∧
    paths costs (sentHole (crossed .unknown)) atCost=some [bothFees,splitMenu] ∧
    available costs (sentHole (crossed .unknown)) .refund atCost=some true ∧
    available costs (sentHole (crossed .unknown)) .repeatRegress atCost=some false ∧
    paths costs (sentHole (crossed .unknown)) q=some [] ∧
    available costs (sentHole (crossed .unknown)) .refund q=some false ∧
    available costs (gotHole silent) .refund atCost=none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Repeat.Immediate.SeriesLink.Inbox.Channel
