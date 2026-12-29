import Dogma.RefusalPastClaim
import Dogma.TwoDenialsTests
import Dogma.ReceiptCopiesTests

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 12500
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Past.Trials
open Receipt Later Redress Redress.Cooperate ByPosition
open Denials.Examples (story old span)
open Ordered.Trials (tm)
open ByPosition.Copies.Tests (piece)

def caseAt (j n : Nat) : Input :=
  let i := story j
  {i with ledger:={i.ledger with sheets:=[piece 81 n]}}
def test (i : Input) (w := Sequence.sheetFirst) (c := Window.untilDenial)
    (s := Scope.own) (u := Relation.earlier) :=
  (Past.read u w c .atReceipt s .general i).map fun y =>
    (y.1,y.2.account.left,y.2.previous,y.2.fresh,y.2.protectedPart)

def duplicates (n := 82) : Input :=
  let i := story 8 (During.Tests.ask 4)
  {i with ledger:={i.ledger with sheets:=[piece 81 7,piece n 8]}}
def initial (w := Sequence.sheetFirst) (n := 7) := test (caseAt 7 n) w
def good := some (some true,63,false,true,span)
def served := some (some false,63,false,true,span)
def atFive (n : Nat) (s : Scope) := test (caseAt 5 n) .sheetFirst .withTender s



theorem sequence :
    ((Denials.inspect .atReceipt (caseAt 7 2)).map fun x =>
      Denials.was .atReceipt (caseAt 7 2).ledger x (During.Tests.ask 5) old)=some true ∧
    initial .sheetFirst 2=served ∧ initial .denialFirst 2=served ∧
    initial .sheetFirst 3=served ∧ initial .denialFirst 3=good ∧
    initial .sheetFirst 4=good ∧ initial .denialFirst 4=good ∧
    test {(caseAt 7 2) with prior:=none}=some (none,63,false,true,span) := by
  repeat' first | apply And.intro | rfl



theorem carryOnly :
    atFive 7 .carry=some (some true,63,true,false,span) ∧
    atFive 7 .own=some (some true,63,true,false,none) ∧
    atFive 2 .carry=some (some false,63,false,false,none) ∧
    atFive 4 .carry=some (some true,63,false,false,none) ∧
    test (caseAt 5 3) .denialFirst .withTender .carry=some (some true,63,false,false,none) := by
  repeat' first | apply And.intro | rfl

theorem separate :
    Denials.examine .withTender .atReceipt .own .general duplicates=none ∧
    test duplicates .sheetFirst .withTender=good ∧
    test duplicates .sheetFirst .withTender .own .referenceFirst=good ∧
    test (duplicates 81)=none := by
  repeat' first | apply And.intro | rfl

def foreignLeaf : Input :=
  let i := caseAt 7 2
  {i with ledger:={i.ledger with sheets:=[{piece 81 2 with lines:=[⟨2,37,some 9⟩]}]}}

theorem number :
    test foreignLeaf=good ∧ test (caseAt 7 2)=served ∧
    test {(story 7) with prior:=some (Denials.Examples.outsider 2 3)}=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Past.Trials
