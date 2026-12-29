import Dogma.OfferedThenTaken
import Dogma.EarlyReceiptReferenceTests
import Dogma.RefusalPastTrials
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 18000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Meeting.Trials
open Receipt Later Redress Redress.Cooperate ByPosition
open Ordered.Trials (six tm)
open Denials.Examples (story)
open ByPosition.EarlyReceiptReference.Tests (cited6 laterPaid twins allPaid answered again askedAt)
def see (g : Step) (i:=story 7) (u:=Relation.earlier) (cs:=cited6) :=
  (Meeting.inspect u .sheetFirst .untilDenial .atReceipt .own .general six cs i g).map fun z =>
    (z.1.1,z.1.2.account.left,z.2.1.lo,z.2.1.hi,z.2.2.1.left,z.2.2.1.confirm,
      z.2.2.2.1,z.2.2.2.2.1)
def accepted (ss : List Sheet) (e:=laterPaid) : Step := ⟨e,tm 10,ss⟩



theorem steps :
    see (accepted [])=some (some true,63,37,100,0,true,0,100) ∧
    see (accepted twins)=some (some true,63,37,100,0,true,37,63) ∧
    see (accepted twins) (story 7) .referenceFirst=see (accepted twins) ∧
    see (accepted (allPaid::twins))=some (some true,63,37,100,0,false,100,0) ∧
    see (accepted ({allPaid with face:=99}::twins))=see (accepted twins) := by
  repeat' first | apply And.intro | rfl

def switched (k units : Nat) :=
  {laterPaid with paid:={laterPaid.paid with uid:=k,what:={laterPaid.paid.what with units:=units}}}

theorem identity :
    see (accepted [] (answered again))=none ∧
    see (accepted [] (askedAt 4))=none ∧
    see (accepted twins) (story 7) .earlier []=none ∧
    see (accepted twins) (story 7) .earlier [(2,6)]=none ∧
    see (accepted twins) (story 7) .earlier [(3,7)]=none ∧
    see (accepted [] (switched 3 62))=none ∧
    see (accepted [] (switched 4 63))=none ∧
    see (accepted [] {laterPaid with paid:={laterPaid.paid with time:=tm 7}})=none ∧
    see (accepted [{allPaid with time:=tm 7}])=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Meeting.Trials
