import Dogma.RiderTimeBalance

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 8500000

namespace Dogma.Personal.Transfer.Collateral.Damage.Reliance.RiderTime.Tests

open Sample (expected citizen ended damage additional priceDrop)

def narrow : Lost.Reading := ⟨true,false⟩
def signing : Moment := ⟨1,1⟩
def agreedOn : Moment := ⟨1,2⟩
def changeOn : Moment := ⟨1,3⟩
def atPayment : Moment := ⟨2,1⟩


def paper : Origin :=
  ⟨{bank with citizen:=true,totalPaymentLimit:=some 5},loan 7 10,⟨9,7,3⟩,signing⟩


def loss : Rider := {additional with term:={additional.term with appliesToDecline:=false}}
def fall : Rider := {additional with term:={additional.term with appliesToEnd:=false}}
def atCut (i : Input) (t : Moment) := {i with file:={i.file with cut:=t}}
def beforeLoss := atCut (citizen ended) agreedOn
def beforeLease := atCut (citizen damage) agreedOn
def proofNow := {expected 4 with confirmed:=agreedOn}
def differentNumber := {loss with term:={loss.term with instrument:=101}}
def deferred := {loss with term:={loss.term with effective:=changeOn}}
def early (r : Rider) := stamp Lost.law paper r agreedOn .loss
def textStamp : Option Stamp := some ⟨agreedOn,.voidByText⟩
def broadStamp : Option Stamp := some ⟨agreedOn,.voidByExtension⟩
def limitStamp : Option Stamp := some ⟨agreedOn,.literalLimit⟩

theorem first :
    origin beforeLoss=paper ∧ origin beforeLease=paper ∧
    inspect Lost.law paper loss signing=⟨none,none,none⟩ ∧
    inspect Lost.law paper loss agreedOn=⟨textStamp,none,none⟩ ∧
    inspect narrow paper loss agreedOn=⟨textStamp,none,none⟩ ∧
    inspect Lost.law paper fall agreedOn=⟨none,broadStamp,none⟩ ∧
    inspect narrow paper fall agreedOn=⟨none,limitStamp,none⟩ ∧
    inspect narrow paper additional agreedOn=⟨textStamp,limitStamp,none⟩ ∧
    inspect Lost.law paper additional agreedOn=⟨textStamp,broadStamp,none⟩ ∧
    inspect Lost.law paper deferred agreedOn=⟨textStamp,none,none⟩ ∧
    inspect Lost.law paper {loss with agreedAt:=signing} signing=
      ⟨some ⟨signing,.voidByText⟩,none,none⟩ ∧
    stamp Lost.law (origin ended) loss agreedOn .loss=some ⟨agreedOn,.notCitizen⟩ := by
  repeat' first | apply And.intro | rfl

theorem identification :
    early loss=textStamp ∧ early differentNumber=none ∧
    early {loss with term:={loss.term with surety:=3}}=none ∧
    early {loss with term:={loss.term with creditor:=3}}=none ∧
    early {loss with term:={loss.term with collateral:=8}}=none ∧
    early {loss with term:={loss.term with deal:=12}}=none ∧
    early {loss with term:={loss.term with loan:=8}}=none ∧
    early {loss with term:={loss.term with signature:=agreedOn}}=none ∧
    early {loss with term:={loss.term with suretyAccepts:=false}}=none ∧
    early {loss with term:={loss.term with creditorAccepts:=false}}=none ∧
    early {loss with term:={loss.term with effective:=signing}}=none ∧
    early {loss with agreedAt:=⟨1,0⟩}=none ∧
    early {loss with term:={loss.term with term:=.separate 75}}=textStamp ∧
    observe Lost.law Checked.conflict loss agreedOn none=none ∧
    observe Lost.law {beforeLoss with facts:={beforeLoss.facts with p:=3}} loss agreedOn none=none := by
  repeat' first | apply And.intro | rfl



def switchEvent := {beforeLoss with facts:={beforeLoss.facts with event:=.lease}}
def startView (i : Input) (r : Rider) (x := proofNow) :=
  run .start Lost.law i (some x) r .shortfall

theorem waysChange :
    effect Lost.law beforeLoss.facts (some loss.term)=.void ∧
    considerRider .start Lost.law beforeLoss proofNow loss .shortfall=some [] ∧
    effect Lost.law switchEvent.facts (some loss.term)=.ordinary ∧
    startView beforeLoss loss=⟨some ⟨textStamp,none,some 4⟩,5,[]⟩ ∧
    startView switchEvent loss=startView beforeLoss loss ∧
    startView beforeLease loss=startView beforeLoss loss ∧
    startView beforeLease fall=⟨some ⟨none,broadStamp,some 4⟩,5,[]⟩ ∧
    startView beforeLoss loss (expected 4)=⟨some ⟨textStamp,none,none⟩,5,[]⟩ ∧
    startView beforeLoss deferred=startView beforeLoss loss ∧
    considerRider .start Lost.law beforeLoss proofNow deferred .shortfall=none ∧
    effect Lost.law beforeLoss.facts (some differentNumber.term)=.void ∧
    startView beforeLoss differentNumber=⟨some ⟨none,none,some 4⟩,5,[]⟩ := by
  repeat' first | apply And.intro | rfl



theorem notRecoverable :
    (¬ ∃ f : Effect Term → Option Stamp, ∀ r : Rider,
      f (effect Lost.law beforeLoss.facts (some r.term))=early r) ∧
    (¬ ∃ f : List (Decision × Decision) → Option Stamp, ∀ r : Rider,
      f (startView beforeLoss r).decisions=early r) := by
  constructor
  · rintro ⟨f,h⟩
    have a : f .void=textStamp := h loss
    have b : f .void=none := h differentNumber
    cases a.symm.trans b
  · rintro ⟨f,h⟩
    have a : f []=textStamp := h loss
    have b : f []=none := h fall
    cases a.symm.trans b

def amounts (i : Input) (r : Rider) (l:=Lost.law) (x:=expected 4) (m:=Measure.shortfall) :=
  (run .start l i (some x) r m).decisions.map fun p =>
    (p.1.applies,p.1.byLaw,p.1.payable,p.2.applies,p.2.byLaw,p.2.payable)

def pair (k : Effect Term) (n : Nat) (p : Option Nat) := [(k,n,p,k,n,p)]

theorem balances :
    amounts (citizen ended) loss=pair .void 4 (some 1) ∧
    amounts (citizen ended) loss narrow=pair .void 4 (some 1) ∧
    amounts (citizen damage) loss=pair .ordinary 2 (some 3) ∧
    amounts (citizen damage) fall=pair .void 2 (some 3) ∧
    amounts (citizen damage) fall narrow=pair (.agreed .unchanged) 2 (some 5) ∧
    amounts (citizen ended) fall narrow=pair .ordinary 4 (some 1) ∧
    amounts ended loss=pair (.agreed .unchanged) 4 (some 5) ∧
    amounts priceDrop fall=pair .ordinary 0 (some 5) ∧
    amounts (citizen damage) fall Lost.law (expected 4) .damage=pair .void 3 (some 2) ∧
    amounts (citizen ended) loss Lost.law (expected 0)=pair .void 0 (some 5) := by
  repeat' first | apply And.intro | rfl

def otherFile := Checked.moveTo (citizen ended)
def otherProof := {expected 4 with instrument:=101}
def absentProof := {citizen ended with facts:={(citizen ended).facts with relianceAsOf:=none}}
def noCause := {citizen ended with facts:={(citizen ended).facts with affectedByK:=false}}
def priceEight :=
  let i := citizen damage
  {i with facts:={i.facts with now:={i.facts.now with netSaleProceeds:=8}}}

theorem boundaries :
    amounts (citizen ended) differentNumber=[] ∧
    amounts (citizen ended) loss Lost.law otherProof=[] ∧
    amounts otherFile loss Lost.law otherProof=[] ∧
    amounts otherFile differentNumber=[] ∧
    amounts otherFile differentNumber Lost.law otherProof=pair .void 4 (some 1) ∧
    stamp Lost.law (origin otherFile) differentNumber agreedOn .loss=textStamp ∧
    amounts (citizen ended) deferred=[] ∧
    (startView (citizen ended) deferred (expected 4)).observed=some ⟨textStamp,none,some 4⟩ ∧
    amounts (citizen ended) {loss with term:={loss.term with surety:=3}}=pair .ordinary 4 (some 1) ∧
    amounts noCause loss=pair .void 0 (some 5) ∧
    amounts noCause loss ⟨false,true⟩=pair .void 4 (some 1) ∧
    amounts noCause loss ⟨false,false⟩=pair .void 4 (some 1) ∧
    amounts absentProof loss=[] ∧
    observe Lost.law absentProof loss agreedOn none=some ⟨textStamp,none,none⟩ ∧
    amounts priceEight fall=pair .void 1 (some 4) ∧
    observe Lost.law priceEight fall agreedOn (some (expected 4))=
      observe Lost.law (citizen damage) fall agreedOn (some (expected 4)) := by
  repeat' first | apply And.intro | rfl



theorem evidence :
    run .start Lost.law (citizen ended) none loss .shortfall=
      ⟨some ⟨textStamp,none,none⟩,5,[]⟩ ∧
    inspect Lost.law paper loss atPayment (some (expected 0))=⟨textStamp,none,some 0⟩ ∧
    inspect Lost.law paper loss atPayment (some (expected 4))=⟨textStamp,none,some 4⟩ ∧
    startView (citizen ended) loss {expected 4 with confirmed:=⟨2,2⟩}=
      ⟨some ⟨textStamp,none,none⟩,5,[]⟩ ∧
    startView (citizen ended) loss {expected 4 with forDate:=agreedOn}=
      ⟨some ⟨textStamp,none,none⟩,5,[]⟩ ∧
    startView (citizen ended) loss {expected 4 with holder:=3}=
      ⟨some ⟨textStamp,none,none⟩,5,[]⟩ ∧
    startView (citizen ended) loss otherProof=⟨some ⟨textStamp,none,none⟩,5,[]⟩ := by
  repeat' first | apply And.intro | rfl

def special := {fall with term:={fall.term with term:=.separate 75}}
def limited := {fall with term:={fall.term with term:=.cap 1}}

theorem content :
    amounts (citizen damage) special=pair .void 2 (some 3) ∧
    amounts (citizen damage) special narrow=pair (.agreed (.separate 75)) 2 none ∧
    amounts (citizen damage) limited narrow=pair (.agreed (.cap 1)) 2 (some 4) ∧
    amounts (citizen damage) additional narrow=pair (.agreed .unchanged) 2 (some 5) ∧
    amounts (citizen ended) additional narrow=pair .void 4 (some 1) := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Transfer.Collateral.Damage.Reliance.RiderTime.Tests
