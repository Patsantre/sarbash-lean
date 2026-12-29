import Dogma.SingleOriginal
import Dogma.OriginalOrderedTests

set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition
open Receipt Later

namespace Examples
open Ordered.Trials

def signed63 := {a63 with answer:=some (receiptAt 3 63 6)}
def answerAt (u : Relation) (a : Ledger) :=
  (ByPosition.read u .atReceipt a).map fun s => (s.left,s.confirm)
def public (a : Ledger) :=
  (Ordered.readAt .atReceipt a).map fun s => (s.left,s.confirm)
def due (u : Relation) (a : Ledger) :=
  (verify u a).map fun x => (a.entries.zip x.reports).map fun p =>
    remainingNeed .atReceipt a x p.1 p.2
def closed := pair (togetherAt 5) signed63 6
def tie := pair (togetherAt 4) a63 4

theorem repeat3622 :
    public tie=none ∧ answerAt .earlier tie=none ∧
    answerAt .referenceFirst tie=some (0,true) ∧
    due .referenceFirst tie=some [⟨false,false,false⟩,⟨true,false,false⟩] ∧
    answerAt .earlier (pair (togetherAt 5) a63 5)=some (0,true) ∧
    public closed=some (0,true) ∧ answerAt .earlier closed=some (0,false) ∧
    answerAt .referenceFirst closed=some (0,false) ∧
    due .referenceFirst closed=some [⟨false,false,false⟩,⟨false,false,false⟩] := by
  repeat' first | apply And.intro | rfl

theorem notAgain :
    answerAt .referenceFirst (pair (togetherAt 4) signed63 6)=some (0,false) ∧
    answerAt .referenceFirst (pair (togetherAt 3) signed63 6)=none ∧
    answerAt .referenceFirst (pair (togetherAt 5)
      {a63 with answer:=some (backAt 3 6 (some 63))} 6)=none ∧
    answerAt .referenceFirst (pair (togetherAt 5)
      {signed63 with papers:={signed63.papers with original:=some {six with atTime:=tm 2}}} 6)=none ∧
    answerAt .referenceFirst (pair {a37 with answer:=some (receiptAt 2 37 5)}
      signed63 6)=some (0,true) ∧
    answerAt .referenceFirst (pair (firstBack 5 false) signed63 6)=some (0,true) := by
  repeat' first | apply And.intro | rfl

end Examples
end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.ByPosition
