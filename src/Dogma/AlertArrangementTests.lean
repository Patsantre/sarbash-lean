import Dogma.AlertArrangementProof
import Dogma.AlertInformationTests
set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 7800000
namespace Dogma.Personal.Alert.Arrangement.Tests
open Against (book called lack)
open Information.Tests (b)

def next : Defect := ⟨2,⟨1,2⟩⟩
def two := {book with issues:=[lack,next],told:=[⟨0,2,23,1,⟨2,0⟩⟩]}
def rule : Pact := ⟨book.p.obligation.debt,100,0,2,⟨1,0⟩,.yes,[2],false⟩
def retained := {rule with exceptFor:=[],retain:=true}

def inspect (p : Option Pact) (v := View.byDefect .all) (f:=two)
    (w:=Basis.claim) (q:=called) (t:=b.cut) :=
  (offer {b with cut:=t} f p w v q).map fun r =>
    (r.mustTell.map Defect.id,r.notTold.map Defect.id,r.notSent.map Paper.id,r.lostIssues.map Defect.id)

theorem agreement :
    inspect none=some ([1,2],[2],[],[1,2]) ∧
    inspect none (.byDefect .each)=some ([1,2],[2],[],[2]) ∧
    inspect (some rule)=some ([1],[],[],[]) ∧
    inspect (some retained)=some ([1,2],[2],[],[]) ∧
    inspect (some {rule with surety:=1})=none ∧
    inspect (some {rule with debtor:=1})=none ∧
    inspect (some {rule with undertaking:=101})=none ∧
    inspect (some {rule with agreed:=book.p.called})=none ∧
    inspect (some {rule with effective:=.unknown})=none ∧
    inspect none .byRequest two .claim {called with units:=41}=none ∧
    inspect none .byRequest two .claim called ⟨2,0⟩=none := by
  repeat' first | apply And.intro | rfl

def answer (t : Moment) (f:=two) := {f with told:=f.told++[(⟨0,2,23,2,t⟩ : Sent)]}
def sent := answer ⟨2,0⟩
def claims := {sent with proof:=[⟨77,22,⟨1,1⟩,false,true⟩]}
def defence := {sent with proof:=[⟨77,2,⟨1,2⟩,true,false⟩]}
theorem papers :
    inspect none .byRequest claims=some ([1,2],[],[77],[1,2]) ∧
    inspect none (.byDefect .each) claims=some ([1,2],[],[],[]) ∧
    inspect none (.byDefect .each) defence=some ([1,2],[],[77],[2]) ∧
    inspect none .byRequest defence=some ([1,2],[],[],[]) ∧
    inspect none .byRequest {claims with issues:=[]}=some ([],[],[77],[]) ∧
    inspect none .byRequest {claims with sent:=[⟨0,2,23,77,⟨2,0⟩⟩]}=some ([1,2],[],[],[]) ∧
    inspect none .byRequest {claims with sent:=[⟨0,2,23,77,⟨2,1⟩⟩]}=some ([1,2],[],[77],[1,2]) ∧
    inspect none .byRequest {claims with issues:=[lack,lack]}=none ∧
    inspect none .byRequest {claims with proof:=claims.proof++defence.proof}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Alert.Arrangement.Tests
