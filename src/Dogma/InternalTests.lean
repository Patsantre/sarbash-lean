import Dogma.InternalJournal
set_option autoImplicit false
set_option maxHeartbeats 9500000
set_option maxRecDepth 19000
namespace Dogma.Assumption.Takeover.Internal.Tests
open Compare.D (outlay)
def a : Text :=
  ⟨⟨17,7,91,4,1,2,3⟩,⟨7,17,8,.agreement,2,1,.doAct,.money 1,100⟩,
    ⟨true,true,true⟩,.ordinary,none⟩
def x (m:=40) : Internal.Record :=
  ⟨a,[⟨a,1,⟨2,1⟩⟩,⟨a,3,joined⟩],outlay m⟩
def neutral : File := ⟨[],.yes,.no⟩
def info (k:=some 15) (b:=neutral) (m:=40) : Facts := ⟨a,outlay m,joined,k,b⟩
def opinion (k:=some 15) (v:=Reading.part) (b:=neutral) (m:=40) :=
  result (x m) .byPayment (info k b m) v
def invoice (k:=some 15) (v:=Reading.part) (b:=neutral) (m:=40) (q:=25) :=
  inquire (x m) .byPayment (info k b m) v q

theorem ledger :
    opinion=some (.claim 25) ∧ opinion (some 0)=some (.claim 40) ∧
    opinion (some 40)=some .own ∧ opinion none=some .openAllocation ∧
    opinion (some 41)=none ∧ opinion (some 15) .full=some .short ∧
    opinion (some 0) .full neutral 100=some (.claim 100) ∧
    invoice=some (.title (right .part 25) .missingTerm) ∧
    invoice (some 15) .part neutral 40 40=some (.conditional (right .part 40) .otherTerms) ∧
    invoice (some 15) .full=some (.gap .notSoleFull) ∧
    invoice none=some (.conditional (right .part 25) .unknown) ∧
    invoice (some 0) .full neutral 100 100=some (.title (right .full 100) .missingTerm) ∧
    invoice (some 40) .part neutral 40 40=some (.conditional (right .part 40) .otherTerms) ∧
    invoice (some 0) .part neutral 40 41=none ∧
    invoice (some 0) .part neutral 101 40=none := by
  repeat' first | apply And.intro | rfl

def attempt (y : Internal.Record) :=
  result y .byPayment {info with payment:=y.transfer} .part
def cast (p q r : Nat) := attempt {x with transfer:={(outlay 40) with fact:=.paid p q r 40}}
def proposed (f : Facts) := result x .byPayment f .part
theorem underlying :
    cast 3 1 2=some (.claim 25) ∧ cast 4 1 2=none ∧ cast 3 2 2=none ∧ cast 3 1 3=none ∧
    attempt {x with transfer:={outlay 40 with debt:=8}}=none ∧
    attempt {x with transfer:={outlay 40 with order:=1}}=none ∧
    attempt {x with signed:=[⟨a,1,joined⟩]}=none ∧
    attempt {x with signed:=[⟨a,1,joined⟩,⟨a,3,paid⟩]}=none ∧
    proposed {info with text:={a with ref:={a.ref with version:=5}}}=none ∧
    proposed {info with payment:={outlay 40 with id:=4}}=none ∧
    proposed {info with effective:=⟨3,4⟩}=none := by
  repeat' first | apply And.intro | rfl

def paper : Offer := ⟨a,90,8,2,3,.thing 23,1,true,joined⟩
def votes (p q : Offer) (d:=joined) (signer:=2) : Agreement :=
  ⟨p,[⟨p,signer,joined⟩,⟨q,3,d⟩]⟩
def offered (b : Agreement) (why:=Evidence.no) : File := ⟨[b],.yes,why⟩
def both := votes paper paper
def byPact (b : Agreement) (t:=Timing.byPayment) :=
  result x t (info (some 15) (offered b)) .part
def effect (p : Offer) := byPact (votes p p)
def withFile (b : File) := opinion (some 15) .part b
def nature : File := {neutral with nature:=.yes}

theorem attribution :
    byPact both=some (.excluded .yes .no) ∧
    byPact (votes paper paper paid)=some (.excluded .yes .no) ∧
    byPact (votes paper paper paid) .beforePayment=some (.claim 25) ∧
    byPact (votes paper paper ⟨3,4⟩)=some (.claim 25) ∧
    byPact (votes paper paper joined 1)=some (.claim 25) ∧
    byPact (votes paper {paper with version:=9})=some (.claim 25) ∧
    byPact (votes paper {paper with asset:=.thing 24})=some (.claim 25) ∧
    effect {paper with inPlace:=false}=some (.claim 25) ∧
    effect {paper with toWhom:=1}=some (.claim 25) ∧
    effect {paper with start:=⟨3,4⟩}=some (.claim 25) ∧
    effect {paper with text:={a with subject:={a.subject with units:=99}}}=some (.claim 25) ∧
    withFile nature=some (.excluded .no .yes) ∧
    withFile (offered both .yes)=some (.excluded .yes .yes) ∧
    withFile (offered both .unknown)=some (.excluded .yes .unknown) ∧
    withFile (offered both .conflict)=some .conflict ∧
    withFile {neutral with complete:=.no}=some (.openException .unknown .no) ∧
    withFile {neutral with nature:=.unknown}=some (.openException .no .unknown) ∧
    invoice (some 15) .part (offered both)=some (.conditional (right .part 25) .excluded) ∧
    invoice (some 15) .part nature=some (.conditional (right .part 25) .excluded) := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Takeover.Internal.Tests
