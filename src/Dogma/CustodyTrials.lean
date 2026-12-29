import Dogma.CustodyAnswer
import Dogma.OfferedThenTakenTrials


set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody
open Receipt Later Redress Redress.Cooperate ByPosition
open ByPosition.EarlyReceiptReference


set_option maxRecDepth 25000
set_option maxHeartbeats 12000000
namespace Tests
open Ordered.Trials (tm six backAt a37 fromK askAt receiptAt)
open ByPosition.EarlyReceiptReference.Tests (blank sign laterPaid twins cited6 askedAt allPaid)
open Denials.Examples (story)

def facts (e : Entry) (o : Offer) : Input :=
  let i := story 8 o
  {i with ledger:={i.ledger with entries:=[e],sheets:=twins}}

def byOffer (r : Reply) := facts a37 {During.Tests.ask 5 with reply:=some r}
def reserve := backAt 3 7 none
def once := byOffer reserve
def endorse := Meeting.Trials.accepted [] {laterPaid with answer:=some (backAt 3 10 (some 63))}
def signed := Meeting.Trials.accepted [] {laterPaid with answer:=some (receiptAt 3 63 10)}
def payment := Meeting.Trials.accepted []
def oldView (i : Input) (g : Meeting.Step) :=
  (Meeting.inspect .earlier .sheetFirst .untilDenial .atReceipt .own .general six cited6 i g).map
    fun z => (z.2.2.1.confirm,z.2.2.2.2.2)
def use (i : Input) (g : Meeting.Step) (u:=Relation.earlier) (cs:=cited6) :=
  (report u .sheetFirst .untilDenial .atReceipt .own .general six cs i g).map fun p =>
    let z := p.2.2.2
    (retainedNumber p.1,p.2.2.1.lo,p.2.2.1.hi,z.1.left,z.1.confirm,z.2.2.2)

theorem second :
    oldView once endorse=some (false,[blank,blank]) ∧
    use once endorse=none ∧
    use once payment=some (some 6,37,100,0,true,[blank,sign]) ∧
    use once signed=some (some 6,37,100,0,false,[blank,blank]) ∧
    use once (Meeting.Trials.accepted [allPaid])=some (some 6,37,100,0,false,[blank,blank]) ∧
    use (facts a37 (During.Tests.ask 5)) endorse=some (none,37,100,0,false,[blank,blank]) := by
  repeat' first | apply And.intro | rfl

theorem invalid :
    use (byOffer {reserve with address:=fromK 2 7}) payment=none ∧
    use (byOffer {reserve with address:={reserve.address with sender:=11}}) payment=none ∧
    use (byOffer {reserve with address:={reserve.address with recipient:=20}}) payment=none ∧
    use (byOffer {reserve with address:={reserve.address with debt:=9}}) payment=none ∧
    use (byOffer (backAt 3 3 none)) payment=none ∧
    use (byOffer (backAt 3 9 none)) payment=none ∧
    use (byOffer {reserve with returned:=some ⟨7,true,none⟩}) payment=none ∧
    use once (Meeting.Trials.accepted [] {laterPaid with answer:=some (backAt 3 10 none)})=none := by
  repeat' first | apply And.intro | rfl

def issued (j : Nat) : Entry :=
  {a37 with answer:=some {backAt 2 j none with separate:=some 37}}
def early (q j : Nat) : Input :=
  {facts (issued j) {During.Tests.ask q with protest:=some (During.Tests.refusal 3 7 .issue)}
    with prior:=none}
def stillDue := some ((none : Option Key),37,100,0,true,[blank,sign])

theorem interval :
    oldView (early 4 6) (Meeting.Trials.accepted [] (askedAt 4))=none ∧
    use (early 4 6) (Meeting.Trials.accepted [] (askedAt 4))=stillDue ∧
    use (early 5 6) payment=stillDue ∧ use (early 5 6) payment .earlier []=none ∧
    use (early 5 5) payment=none ∧ use (early 5 5) payment .referenceFirst=stillDue ∧
    use (early 5 4) payment .referenceFirst=none ∧
    use (early 5 6) endorse=none ∧
    use (early 5 6) (Meeting.Trials.accepted [] (askedAt 4))=none ∧
    use (early 5 6) payment .earlier [(3,7)]=none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody
