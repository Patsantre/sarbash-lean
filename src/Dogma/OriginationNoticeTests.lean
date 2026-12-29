import Dogma.OriginationObjection
import Dogma.OriginationPaperTests
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 25000
namespace Dogma.Personal.Alert.Arrangement.Source.Tests
open Papers.Listing.Bundle.Tests (j c prior)
def net := Papers.Listing.Bundle.Tests.net
open Against (book called lack paper)

def later : Defect := ⟨9,⟨2,0⟩⟩
def quiet := {book with p:={book.p with amount:=40},joined:=[],issues:=[lack,later]}
def heard := {quiet with letters:=(paper 22).letters}
def announcedAll := {heard with p:=book.p}
def joined := {quiet with joined:=book.joined}
def priorDay := {prior with time:=⟨0,1⟩}
def protest (f : File) (d:=lack) (q:=called) (x:=j) (view:=View.byDefect .each) (w:=Basis.claim) :=
  (reconsider c x f w view q).map fun r => decide (d ∈ r.lostIssues)
def beforePay (f : File) (t : Moment) (ps : List (Item Delivery):=[]) (ok:=Evidence.yes) :=
  (inquiry c j.birth ps ok {f with stop:=t} .claim .byRequest).map
    fun x => (x.mustTell.map Defect.id,x.notTold.map Defect.id,x.notSent.map Paper.id)
def compared := Joint.read .nominal net heard none .claim .byRequest called

theorem old :
    oppose .objection .claim .each quiet lack net.payment net.claim net.paid net.reading [] called net.cut=none ∧
    compared=none ∧ protest quiet=some false ∧ protest quiet later=some false ∧
    protest heard=some true ∧ protest heard later=some true ∧
    protest heard lack called j .byRequest=some true ∧
    protest heard lack called j .byRequest .lawsuit=some false ∧
    protest joined lack called j .byRequest .lawsuit=some true ∧
    protest announcedAll=some true ∧
    protest announcedAll lack called {j with previous:=[priorDay]}=none ∧
    protest heard lack called {j with previous:=[priorDay]}=some true ∧
    protest heard lack called {j with previous:=[]}=some true := by
  repeat' first | apply And.intro | rfl

def sent (k : Key) (t : Moment) : Sent := ⟨0,2,22,k,t⟩
def told := {heard with told:=[sent 1 ⟨1,4⟩]}
def both := {heard with told:=[sent 1 ⟨1,4⟩,sent 9 ⟨2,0⟩]}
def exhibit := {both with proof:=[⟨81,22,⟨1,4⟩,false,true⟩]}
def blank : Option (List Key × List Key × List Key) := some ([],[],[])

theorem dates :
    beforePay heard ⟨1,3⟩=blank ∧ beforePay heard ⟨1,4⟩=some ([1],[1],[]) ∧
    beforePay heard ⟨2,0⟩=some ([1],[1],[]) ∧
    beforePay heard ⟨2,1⟩ [prior]=some ([1,9],[1,9],[]) ∧
    beforePay quiet ⟨2,1⟩ [prior]=blank ∧ beforePay joined ⟨2,1⟩ [prior]=some ([1,9],[1,9],[]) ∧
    beforePay told ⟨1,4⟩=some ([1],[1],[]) ∧
    beforePay told ⟨2,1⟩ [prior]=some ([1,9],[9],[]) ∧
    beforePay both ⟨2,1⟩ [prior]=some ([1,9],[],[]) ∧
    beforePay exhibit ⟨2,1⟩ [prior]=some ([1,9],[],[81]) ∧
    beforePay {exhibit with sent:=[sent 81 ⟨2,0⟩]} ⟨2,1⟩ [prior]=some ([1,9],[],[]) ∧
    protest told=some false ∧ protest told later=some true ∧
    protest told lack called j (.byDefect .all)=some true ∧
    protest both=some false ∧ protest both later=some false ∧
    protest exhibit=some false ∧ protest exhibit lack called j .byRequest=some true := by
  repeat' first | apply And.intro | rfl

theorem identity :
    protest heard lack {called with units:=39}=none ∧
    protest heard lack {called with deal:=12}=none ∧
    protest heard lack {called with debtor:=1}=none ∧
    protest {heard with p:={heard.p with amount:=39}}=none ∧
    protest {heard with stop:=⟨2,2⟩}=none ∧
    protest {heard with p:={heard.p with callId:=5}}=none ∧
    protest {heard with p:={heard.p with callId:=50}}=none ∧
    protest {heard with p:={heard.p with obligation:={heard.p.obligation with bound:=99}}}=none ∧
    protest {heard with p:={heard.p with obligation:={heard.p.obligation with
        debt:={heard.p.obligation.debt with units:=99}}}}=none ∧
    protest {heard with letters:=(paper 26).letters}=some false ∧
    protest {heard with letters:=[⟨32,11,⟨1,1⟩,⟨2,0,22⟩⟩]}=some false ∧
    protest {heard with letters:=[⟨32,11,⟨1,3⟩,⟨2,3,22⟩⟩]}=some false ∧
    protest {heard with agreement:=true}=none ∧
    protest heard lack called {j with payable:=.unknown}=none ∧
    beforePay heard ⟨2,1⟩ [prior] .unknown=none ∧
    beforePay heard ⟨2,1⟩ [{prior with time:=⟨1,1⟩}]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Alert.Arrangement.Source.Tests
