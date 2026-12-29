import Dogma.CustodySharedReport
import Dogma.CustodyTrials


set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody.Shared
open Receipt Later Redress Redress.Cooperate ByPosition
open ByPosition.EarlyReceiptReference

set_option maxHeartbeats 10000000
set_option maxRecDepth 24000
namespace Tests

def pos (n : Nat) : Moment := ⟨1,n⟩
def contract : DealFile :=
  ⟨some ⟨8,7,pos 0,⟨20,10,1,100⟩⟩,8,⟨1,7,pos 1,⟨8,20,10,.money 1,100⟩⟩⟩
def bookAt (k : Nat) : File := ⟨contract,.exactAmount,⟨.last,.always⟩,pos k⟩
def note : DebtPaper := ⟨6,8,10,20,pos 1⟩
def cash (e n k : Nat) : Item Delivery := ⟨e,7,pos k,⟨8,10,20,.money 1,n⟩⟩
def ask (e k : Nat) : Address := ⟨8,e,10,20,pos k⟩
def answer (e k : Nat) : Address := ⟨8,e,20,10,pos k⟩
def docs (e k : Nat) : Documents := ⟨some (ask e k),some note,true⟩
def slip (e k n : Nat) : Reply := ⟨answer e k,some n,false,none⟩
def back (e k : Nat) (inscription : Option Nat := none) : Reply :=
  ⟨answer e k,none,false,some ⟨6,true,inscription⟩⟩
def part : Entry := ⟨cash 2 37 2,docs 2 2,none⟩
def priorBack (k : Nat) : Entry :=
  {part with answer:=some {back 2 k with separate:=some 37}}
def protest (e k : Nat) (act := Action.issue) : Protest :=
  ⟨⟨answer e k,act⟩,some 6,none⟩
def tender63 (q j : Nat) : Offer :=
  ⟨cash 3 63 4,1,[⟨.term,1⟩],true,true,⟨true,false,true,[],.citation,.ordinary⟩,none,
   docs 3 q,some (protest 3 j),none⟩
def leaf (id e n t : Nat) (ref : Option Key := some 6) : Sheet :=
  ⟨id,7,8,20,10,pos t,n,[⟨e,n,ref⟩]⟩
def twins := [leaf 81 2 37 8,leaf 82 2 37 8]
def file8 (e : Entry) (o : Offer) (p : Option Protest := none) : Input :=
  ⟨⟨bookAt 8,[e],twins⟩,p,some o⟩
def via (r : Reply) (q := 5) := file8 part {tender63 q 6 with reply:=some r} (some (protest 2 3))
def byFirst (q k : Nat) (r : Option Reply := none) :=
  file8 (priorBack k) {tender63 q 7 with reply:=r}
def pay (q : Nat) (r : Option Reply := none) (xs : List Sheet := []) : Meeting.Step :=
  ⟨⟨cash 3 63 9,docs 3 q,r⟩,pos 10,xs⟩
def cites : Citations := [(3,6)]
def offered := via (back 3 7)
def onceMore := pay 5 (some (back 3 10 (some 63)))
def leaf63 := leaf 83 3 63 10
def newLeaf (s : Sheet) := pay 5 none [s]
def run (i : Input) (g : Meeting.Step) (u := Relation.earlier) (cs := cites)
    (clock := Window.untilDenial) :=
  Custody.report u .sheetFirst clock .atReceipt .own .general note cs i g
def summary16 (i : Input) (g : Meeting.Step) (u := Relation.earlier) (cs := cites)
    (clock := Window.untilDenial) :=
  (run i g u cs clock).map fun y =>
    let b := y.2.2.2
    (Custody.retainedNumber y.1,y.2.1.2.account.left,y.2.2.1.lo,y.2.2.1.hi,
      b.1.left,b.1.confirm,b.2.2.2)
def clear : Need := ⟨false,false,false⟩
def pendingSign : Need := ⟨true,false,false⟩
def outstanding (held : Option Key) := some (held,63,37,100,0,true,[clear,pendingSign])
def settled (held : Option Key) := some (held,63,37,100,0,false,[clear,clear])
def sameTrack (viaOffer : Bool) (k : Nat) :=
  if viaOffer then file8 part {tender63 5 7 with reply:=some (back 3 k)}
  else file8 {part with answer:=some (back 2 k)} (tender63 5 7)
def tracks (k : Nat) (u : Relation) :=
  (summary16 (sameTrack false k) (pay 5) u,summary16 (sameTrack true k) (pay 5) u)
def stage (i : Input) (clock := Window.untilDenial) (u := Relation.earlier)
    (cs := cites) (sc := Scope.own) :=
  (Custody.view u cs .sheetFirst clock .atReceipt sc .general i).map fun y =>
    (y.2.account.left,y.2.fresh,y.2.protectedPart)
def localPart (i : Input) :=
  (Copies.audit .earlier i.ledger).map fun x =>
    During.allowed .untilDenial .atReceipt .own i x
def held : Option Delay.Part := some ⟨37,100⟩
def right63 := some (63,true,held)
def noGround := some (63,false,(none : Option Delay.Part))
def whenDue := byFirst 4 6
def alone (o : Offer) := file8 part o
def requested := tender63 4 7
def shortReply := byFirst 4 6 (some (slip 3 8 62))

def newRun (i : Input) (g : Meeting.Step) (u := Relation.earlier)
    (m := Identification.printed) (cs := cites) :=
  overview m u .sheetFirst .untilDenial .atReceipt .own .general note cs i g

def summaryNow (i : Input) (g : Meeting.Step) (u := Relation.earlier)
    (m := Identification.printed) (cs := cites) :=
  (newRun i g u m cs).map fun y =>
    let b := y.2.2.2
    (Custody.retainedNumber y.1,y.2.1.2.account.left,y.2.2.1.lo,y.2.2.1.hi,
      b.1.left,b.1.confirm,b.2.2.2)

def ways (k : Nat) (u : Relation) :=
  (summaryNow (sameTrack false k) (pay 5) u,summaryNow (sameTrack true k) (pay 5) u)

def now (i : Input) (u := Relation.earlier) :=
  (screen u cites .sheetFirst .untilDenial .atReceipt .own .general i).map fun y =>
    (y.2.account.left,y.2.fresh,y.2.protectedPart)

theorem clockCases :
    tracks 4 .earlier = (none,outstanding (some 6)) ∧
    tracks 5 .earlier = (none,outstanding (some 6)) ∧
    ways 4 .earlier = (none,none) ∧ ways 4 .referenceFirst = (none,none) ∧
    ways 5 .earlier = (none,none) ∧
    ways 5 .referenceFirst = (outstanding none,outstanding (some 6)) ∧
    ways 6 .earlier = (outstanding none,outstanding (some 6)) ∧
    ways 6 .referenceFirst = (outstanding none,outstanding (some 6)) ∧
    newRun (sameTrack true 6) onceMore = none ∧
    newRun (sameTrack false 6) onceMore = none := by
  repeat' first | apply And.intro | rfl

theorem price :
    stage shortReply = none ∧ localPart shortReply = some held ∧
    now whenDue = right63 ∧ now shortReply = right63 ∧
    now (byFirst 4 6 (some (slip 3 8 63))) = noGround ∧
    now (byFirst 4 6 (some (slip 4 8 62))) = none ∧
    summaryNow shortReply (pay 4) = outstanding none ∧
    summaryNow shortReply (pay 4 (some (slip 3 10 63))) = settled none ∧
    newRun shortReply (pay 4 (some (back 3 10))) = none := by
  repeat' first | apply And.intro | rfl

def loose := leaf 83 3 63 10 none
def check (s : Sheet) (m := Identification.byEvent) :=
  summaryNow offered (newLeaf s) .earlier m

theorem separate :
    summary16 offered (newLeaf loose) = outstanding (some 6) ∧
    check loose .printed = outstanding (some 6) ∧
    check loose = settled (some 6) ∧
    check leaf63 = check loose ∧
    check (leaf 83 3 63 10 (some 7)) = outstanding (some 6) ∧
    check (leaf 83 3 62 10 none) = outstanding (some 6) ∧
    check (leaf 83 4 63 10 none) = outstanding (some 6) ∧
    check {loose with sender:=21} = outstanding (some 6) ∧
    check {loose with recipient:=11} = outstanding (some 6) ∧
    check {loose with number:=81} = none ∧ check {loose with number:=6} = none ∧
    (newRun offered (newLeaf loose) .earlier .byEvent).map
      (fun a => a.1.book.sheets) = some (twins ++ [loose]) := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody.Shared
