import Dogma.ReceiptCopiesLaw
import Dogma.SingleOriginalTests

set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition.Copies
open Receipt Later

namespace Tests
open Ordered.Trials
set_option maxHeartbeats 4600000

def piece (num pos : Nat) : Sheet := ⟨num,7,8,20,10,tm pos,37,[⟨2,37,some 6⟩]⟩
def allPaid : Sheet := ⟨83,7,8,20,10,tm 8,100,[⟨2,37,some 6⟩,⟨3,63,some 6⟩]⟩
def pack (ss : List Sheet) (u := 6) (v := a63) : Ledger :=
  {pair {a37 with answer:=some (backAt 2 u none)} v 8 with sheets:=ss}
def ask (a : Ledger) (u := Relation.earlier) :=
  (Copies.inspect u .atReceipt a).map fun p =>
    (p.1.left,p.1.confirm,p.2)
def p := piece 81 7
def q := piece 82 8
def missing63 := some (0,true,37,63,[Need.mk false false false,Need.mk true false false])
def complete := some (0,false,100,0,[Need.mk false false false,Need.mk false false false])

theorem extraCopy :
    ByPosition.read .earlier .atReceipt (pack [p,q])=none ∧
    ByPosition.read .referenceFirst .atReceipt (pack [p,q])=none ∧
    ask (pack [p])=missing63 ∧ ask (pack [q])=missing63 ∧
    ask (pack [p,q])=missing63 ∧ ask (pack [q,p]) .referenceFirst=missing63 ∧
    ask (pack [p,q,allPaid])=complete ∧
    ((audit .earlier (pack [p,q,allPaid])).map fun x =>
      faces (eligibleSheets (pack [p,q,allPaid]) x.base)) = some 174 := by
  repeat' first | apply And.intro | rfl

theorem identity :
    ask (pack [p,p])=none ∧ ask (pack [p,piece 6 8])=none ∧
    ask (pack [p,q] 6 {a63 with answer:=some (backAt 3 7 none)})=none ∧
    ask (pack [p,q] 4)=none ∧ ask (pack [p,q] 4) .referenceFirst=missing63 := by
  repeat' first | apply And.intro | rfl

theorem content :
    ask (pack [p,q,{allPaid with sender:=21}])=missing63 ∧
    ask (pack [p,q,{allPaid with recipient:=11}])=missing63 ∧
    ask (pack [p,q,{allPaid with debt:=9}])=missing63 ∧
    ask (pack [p,q,{allPaid with face:=99}])=missing63 ∧
    ask (pack [p,q,{allPaid with time:=tm 9}])=missing63 ∧
    ask (pack [p,q,{allPaid with time:=tm 3}])=missing63 ∧
    ask (pack [p,q,{allPaid with face:=126,lines:=[⟨3,63,some 6⟩,⟨3,63,some 6⟩]}])=missing63 := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition.Copies
