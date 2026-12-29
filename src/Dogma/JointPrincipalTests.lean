import Dogma.JointPrincipal
import Dogma.PromiseMarkedTests

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

namespace Dogma.Personal.Routes.JointPrincipal.Tests
open Choice Tape
open Choice.Path.Marked.Tests (d p paid surety note)
open Choice.Path.Marked (Note)
open Obligations.Surety (Component)

def pack (k : Component) (n : Nat) : Packet :=
  let b := Choice.Tests.fact
  {b with debt:={b.debt with due:=n,component:=k},prior:=none,means:=none}

def full : Case := ⟨Choice.Path.Cases.noRule,pack .principal 3,7,.no⟩
def cap (n : Nat) : Case :=
  {full with cover:={full.cover with guaranty:={full.cover.guaranty with totalPaymentLimit:=some n}}}
def cut : Moment := ⟨6,20⟩
def old (k : Packet) (es : List (Item Note)) (f:=full) :=
  Choice.Path.Marked.byPact f.cover k .uncovered f.special cut es
def ok (n : Nat) (w : Balance) := some [Choice.Path.Outcome.mk .regular (some n) (some w)]
def refused (n : Nat) := some [Choice.Path.Outcome.mk .regular (some n) none]
def c3 := note 6 (.together (d 3) (p 3)) .principal
def i7 := note 7 (.together (d 7) (p 7)) .interest
def rc := note 8 (.onMain (paid 3)) .principal
def ri := note 9 (.onBail (surety 7)) .interest

theorem former :
    old full.packet [c3]=ok 3 (startAt 3) ∧
    old full.interestFile [i7]=ok 7 (startAt 7) ∧
    old full.packet [c3,i7]=refused 3 ∧
    old full.interestFile [c3,i7]=refused 7 ∧
    old full.packet [rc]=ok 3 ⟨⟨0,3⟩,0,0⟩ ∧
    old full.interestFile [ri]=ok 7 (startAt 0) ∧
    old full.packet [rc,ri]=refused 3 ∧
    old full.interestFile [rc,ri]=refused 7 := by
  repeat' first | apply And.intro | rfl

def atPos (i : Nat) (a : Doc) : Row := ⟨i+20,17,⟨6,i⟩,a⟩
def askD (x : Parts) := Doc.ask .debtor (d x.total) x
def askP (x : Parts) := Doc.ask .surety (p x.total) x
def join (x y : Parts) := Doc.both (d x.total) x (p y.total) y
def payD (r : Key) (x : Parts) := Doc.pay .debtor r (paid x.total) x
def payP (r : Key) (x : Parts) := Doc.pay .surety r (surety x.total) x
def test (es : List Row) (f:=full) (t:=cut) := evaluate f t es
def bill : Parts := ⟨3,7⟩
def x : Parts := ⟨1,4⟩
def y : Parts := ⟨2,3⟩
def fresh := some (beginAt full)
def filed := atPos 6 (join bill bill)
def firstCash := atPos 7 (payD 801 x)
def secondCash := atPos 9 (payP 802 y)
def midway : State := ⟨⟨⟨2,3⟩,0,0⟩,⟨⟨3,7⟩,0,0⟩⟩
def closed : State := ⟨⟨⟨0,1⟩,0,0⟩,⟨⟨0,4⟩,0,0⟩⟩
def history := [filed,firstCash,atPos 8 (join y y),secondCash]

theorem admissible :
    Opening full ∧ Allowed full cut history closed := by
  exact ⟨(ready_iff _).mp rfl,(evaluate_iff ..).mp rfl⟩

theorem freeChoice :
    test [filed]=fresh ∧
    test [atPos 6 (askD bill)]=fresh ∧ test [atPos 6 (askP bill)]=fresh ∧
    test [atPos 6 (askD bill),atPos 7 (askP bill)]=fresh ∧
    test [atPos 6 (askP bill),atPos 7 (askD bill)]=fresh ∧
    test [atPos 6 (join x y)]=fresh ∧
    test [atPos 6 (join ⟨3,0⟩ ⟨0,7⟩)]=fresh ∧
    test [atPos 6 (askD ⟨1,0⟩),atPos 7 (askP ⟨0,7⟩),atPos 8 (askD bill)]=fresh ∧
    test [atPos 6 (join ⟨3,0⟩ ⟨3,0⟩),atPos 7 (join ⟨0,7⟩ ⟨0,7⟩)]=fresh ∧
    test [atPos 6 (askD ⟨0,0⟩)]=none ∧
    test [atPos 6 (join ⟨4,6⟩ bill)]=none ∧
    test [atPos 6 (join bill ⟨2,8⟩)]=none := by
  repeat' first | apply And.intro | rfl

theorem collection :
    test history full ⟨6,6⟩=fresh ∧ test history full ⟨6,7⟩=some midway ∧
    test history full ⟨6,8⟩=some midway ∧ test history=some closed ∧
    credited full closed .debtor=x ∧ credited full closed .surety=y ∧
    test [atPos 6 (askP bill),firstCash]=some midway ∧
    test [firstCash,atPos 8 (askP bill)]=none ∧
    test [firstCash,atPos 8 (askD bill)]=none ∧
    test [firstCash,secondCash]=some closed ∧
    test (history++[atPos 10 (askD ⟨1,0⟩)])=none ∧
    test (history++[atPos 10 (askP ⟨0,1⟩)])=none ∧
    test (history++[atPos 10 (payD 803 bill)])=
      some ⟨⟨⟨0,1⟩,3,0⟩,⟨⟨0,4⟩,7,0⟩⟩ ∧
    test (history++[atPos 10 (payP 803 bill)])=
      some ⟨⟨⟨0,1⟩,0,3⟩,⟨⟨0,4⟩,0,7⟩⟩ := by
  repeat' first | apply And.intro | rfl



def parallel := [atPos 8 (payD 821 ⟨3,0⟩), atPos 9 (payP 822 ⟨0,7⟩)]
def separated : State := ⟨⟨⟨0,3⟩,0,0⟩,startAt 0⟩

theorem attacks :
    old full.packet [rc] (cap 7)=ok 3 ⟨⟨0,3⟩,0,0⟩ ∧
    old full.interestFile [{ri with uid:=rc.uid}] (cap 7)=ok 7 (startAt 0) ∧
    test parallel=some separated ∧ test parallel (cap 7)=none ∧
    test parallel (cap 10)=some separated ∧
    test parallel {(cap 10) with cover:={(cap 10).cover with spent:=1}}=none ∧
    test [firstCash,{secondCash with uid:=firstCash.uid}]=none ∧
    test [firstCash,atPos 9 (payP 801 y)]=none ∧
    test [atPos 8 (payD 821 ⟨3,0⟩),atPos 9 (payP 821 ⟨0,7⟩)]=none ∧
    test [firstCash,atPos 9 (payD 801 x)]=none ∧
    test [firstCash,atPos 9 (payD 802 x)]=some ⟨⟨⟨1,3⟩,0,0⟩,⟨⟨0,7⟩,1,0⟩⟩ ∧
    test [secondCash,firstCash]=none ∧
    test [firstCash,{secondCash with time:=firstCash.time}]=none ∧
    test [firstCash,atPos 9 (payP 801 y)] full ⟨6,8⟩=some midway := by
  repeat' first | apply And.intro | rfl

def wrongSum := atPos 7 (payD 901 ⟨4,6⟩)
def oneLeft : State := ⟨⟨⟨0,3⟩,1,0⟩,⟨⟨1,7⟩,0,0⟩⟩
def duplicateD := [atPos 7 (payD 91 bill),atPos 8 (payP 92 bill)]
def duplicateP := [atPos 7 (payP 92 bill),atPos 8 (payD 91 bill)]

theorem refutations :
    test [wrongSum]=some oneLeft ∧
    money .debtor [wrongSum]=bill.total ∧ (left oneLeft).total=1 ∧
    test [wrongSum,atPos 8 (askP ⟨0,1⟩)]=some oneLeft ∧
    test [wrongSum,atPos 8 (askD ⟨1,0⟩)]=none ∧
    test [wrongSum,atPos 8 (payP 902 ⟨0,1⟩)]=some ⟨⟨⟨0,3⟩,1,0⟩,⟨⟨0,6⟩,0,0⟩⟩ ∧
    test duplicateD=some ⟨⟨⟨0,3⟩,0,3⟩,⟨⟨0,7⟩,0,7⟩⟩ ∧
    test duplicateP=some ⟨⟨⟨0,0⟩,3,0⟩,⟨⟨0,0⟩,7,0⟩⟩ ∧
    test [atPos 7 (payD 91 bill),atPos 8 (askP bill)]=none ∧
    test [atPos 7 (payP 92 bill),atPos 8 (askD bill)]=none := by
  repeat' first | apply And.intro | rfl

theorem guards :
    test [atPos 7 (.pay .debtor 801 {paid 5 with forKey:=100} x)]=none ∧
    test [atPos 7 (.pay .surety 801 {surety 5 with forKey:=7} x)]=none ∧
    test [atPos 7 (.pay .debtor 801 {paid 5 with giver:=3} x)]=none ∧
    test [atPos 7 (.pay .surety 801 {surety 5 with recipient:=3} x)]=none ∧
    test [atPos 7 (.pay .surety 801 {surety 5 with object:=.money 2} x)]=none ∧
    test [atPos 7 (.pay .debtor 801 (paid 4) x)]=none ∧
    test [atPos 7 (payP 801 ⟨0,0⟩)]=none ∧
    test [atPos 7 (.both (d 10) bill (p 9) bill)]=none ∧
    test [atPos 7 (.both (p 10) bill (d 10) bill)]=none ∧
    test [atPos 7 (.ask .surety {p 10 with claimant:=2} bill)]=none ∧
    test [atPos 7 (.ask .debtor {d 10 with currency:=2} bill)]=none ∧
    test [{firstCash with deal:=12}]=none ∧
    test [{firstCash with time:=full.packet.cut}]=none ∧
    test [filed] {full with special:=.yes}=none ∧
    test [filed] {full with special:=.unknown}=none ∧
    test [filed] {full with cover:=Routes.Parts.deal}=none ∧
    test [] {full with cover:={full.cover with guaranty:={full.cover.guaranty with id:=7}}}=none ∧
    test [] {full with cover:={full.cover with
        guaranty:={full.cover.guaranty with covers:=fun c => c==.principal}}}=none ∧
    test [] {full with packet:={full.packet with
      debt:={full.packet.debt with file:={full.packet.debt.file with defaultAt:=none}}}}=none := by
  repeat' first | apply And.intro | rfl





def bail3 := note 8 (.onBail (surety 3)) .principal
def bothBail := [atPos 8 (payP 821 ⟨3,0⟩),atPos 9 (payP 822 ⟨0,7⟩)]
def allP : State := ⟨startAt 0,startAt 0⟩

theorem separateRuns :
    old full.packet [bail3] (cap 7)=ok 3 (startAt 0) ∧
    old full.interestFile [ri] (cap 7)=ok 7 (startAt 0) ∧
    old full.packet [bail3,ri] (cap 10)=refused 3 ∧
    old full.interestFile [bail3,ri] (cap 10)=refused 7 ∧
    test bothBail (cap 7)=none ∧ test bothBail (cap 10)=some allP ∧
    test [atPos 8 (payP 821 bill)] (cap 10)=some allP ∧
    test [atPos 8 (payP 821 ⟨3,0⟩),atPos 9 (payP 821 ⟨0,7⟩)] (cap 10)=none ∧
    test (history++[atPos 11 (join x y)])=none ∧
    test (history++[atPos 11 (join x y)]) full ⟨6,10⟩=some closed ∧
    test [atPos 6 (askP bill),atPos 7 (askD bill),atPos 8 (payP 821 bill)]=some allP := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Routes.JointPrincipal.Tests
