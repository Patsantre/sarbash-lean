import Dogma.PastMention
import Dogma.ReceiptWindowTests

set_option maxRecDepth 6500
set_option maxHeartbeats 1200000
set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.PastMention
open Receipt Later Redress Redress.Cooperate


namespace Examples
open Ordered.Trials
open During.Tests (ask trial)

def file (u := 7) (stop : Option Moment := none) (lifted : Option Moment := none)
    (a := Receipt.Action.issue) (back := 7) (id := 6) : Input :=
  trial {(ask 5) with ended:=stop,protest:=some {(During.Tests.refusal 3 6 a) with
    lifted:=lifted,original:=some id}} u (togetherAt back)

def result (w : Window) (i : Input) :=
  (PastMention.examine w .atReceipt .own .general i).map fun r =>
    (r.account.left,r.account.confirm,r.fresh,r.protectedPart)
def claim := some (63,false,true,some (⟨37,100⟩ : Delay.Part))
def wait := some (63,false,false,(none : Option Delay.Part))
def at7 := file 7

theorem separate :
    During.inspect at7=none ∧
    result .untilDenial (file 6)=some (63,true,true,some ⟨37,100⟩) ∧
    result .untilDenial at7=claim ∧
    result .withTender at7=wait ∧
    result .untilDenial (file 7 (some (tm 7)))=wait ∧
    result .untilDenial (file 7 none (some (tm 7)))=wait := by
  repeat' first | apply And.intro | rfl

theorem fences :
    result .untilDenial (file (a:=.handBack))=none ∧
    result .untilDenial (file (back:=6))=none ∧
    result .untilDenial (file (id:=7))=none ∧
    result .untilDenial (trial {(ask 5) with reply:=some (backAt 3 7 (some 63))}
      7 (togetherAt 7))=none ∧
    result .untilDenial (trial {(ask 5) with papers:=⟨some {(askAt 3 5) with
      recipient:=29},some six,true⟩} 7 (togetherAt 7))=wait := by
  repeat' first | apply And.intro | rfl

theorem exact63 (n : Nat) :
    ((PastMention.examine .untilDenial .atReceipt .own .general at7).bind
      Result.protectedPart).any (fun p => p.covers n) = true ↔ 37 ≤ n ∧ n < 100 := by
  have h : ((PastMention.examine .untilDenial .atReceipt .own .general at7).bind
      Result.protectedPart) = some ⟨37,100⟩ := rfl
  simp [h,Delay.Part.covers,Option.any]

end Examples
end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.PastMention
