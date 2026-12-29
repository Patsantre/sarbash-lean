import Dogma.OriginationPapers
import Dogma.PaperListTests
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 20000
namespace Dogma.Personal.Papers.Listing.Bundle.Tests
open Transfer Transfer.SuretyOutcome
open Listing.Tests (b first second more mine all a d run)
def c : Cover := ⟨bank,loan 7 100,b.payment.primary.terms,.yes,.yes,.literal,[]⟩
def prior : Item Delivery := ⟨50,11,⟨2,0⟩,⟨7,0,1,.money 1,1⟩⟩
def j : Joint := ⟨⟨0,0⟩,[prior],b.payment.paid.delivery,b.cut,.yes,.yes⟩
def net := account c j (unpaid c j)
def packet (n : Nat) (xs : List Sheet) : Packet := ⟨20+n,11,⟨3,n⟩,⟨1,2,100,5,xs⟩⟩
def box := packet 1 [first,second]
def left := packet 1 [first]
def right := packet 2 [second]
def ask (ps : List Packet) (v:=Viewpoint.quotation) (f:=all) (x:=j) (g:=c) :=
  (read g x v f ps).map fun e => (e.1.successor.units,e.1.held,e.2)
def done := some (40,59,Status.remaining [])
def openFacts := some (40,59,Status.openFacts)
def one := some (40,59,Status.remaining [second])

theorem amounts :
    run [Listing.Tests.a,d] .quotation net=some (40,.openFacts) ∧
    run [Listing.Tests.a,{d with time:=Listing.Tests.a.time}]=some (40,.openFacts) ∧
    ask [box]=done ∧ ask [left,right]=done ∧
    ask [box] .quotation all {j with previous:=[]}=some (40,60,.remaining []) ∧
    ask [box] .quotation all {j with previous:=[{prior with what:={prior.what with units:=70}}]}=
      some (30,0,.remaining []) ∧
    ask [box] .exposition=some (40,59,.remaining [more]) ∧
    ask [box] .printed=some (40,59,.remaining [mine]) ∧
    ask [packet 1 [first,second,more,mine]] .exposition=done ∧
    ask [packet 1 [first,second,more,mine]] .printed=done := by
  repeat' first | apply And.intro | rfl

theorem different :
    ask [left]=one ∧ ask [packet 1 [first,first]]=one ∧
    ask [packet 1 [first,{second with edition:=2}]]=one ∧
    ask [packet 1 [first,{second with debt:=net.payment.primary.b}]]=one ∧
    ask [left,{right with what:={right.what with recipient:=3}}]=one ∧
    ask [left,{right with what:={right.what with giver:=0}}]=one ∧
    ask [left,{right with what:={right.what with basis:=99}}]=one ∧
    ask [left,{right with what:={right.what with receipt:=50}}]=one ∧
    ask [left,{right with deal:=12}]=one ∧
    ask [left,{right with time:=⟨5,2⟩}]=one ∧
    ask [{right with time:=⟨2,0⟩},left]=one ∧
    ask [{right with time:=⟨2,1⟩},left]=one ∧
    ask [left,{right with uid:=21}]=openFacts ∧
    ask [left,{right with time:=left.time}]=openFacts ∧
    ask [{box with uid:=50}]=openFacts ∧ ask [{box with uid:=5}]=openFacts ∧
    ask [box] .quotation {all with complete:=.unknown}=openFacts ∧
    ask [box] .quotation ⟨[{first with debt:=net.payment.primary.b}],.yes⟩=openFacts ∧
    ask [box] .quotation all {j with complete:=.unknown}=none ∧
    ask [box] .quotation all {j with previous:=[prior,prior]}=none ∧
    ask [box] .quotation all {j with previous:=[{prior with deal:=21}]}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Papers.Listing.Bundle.Tests
