import Dogma.GuaranteeDefaultPrice
import Dogma.GuaranteeRelianceTests
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 32000
namespace Dogma.Guarantee.Ceiling.Delay.Trial
open Review (old)
def tooLate := Ledger.money 12 18 2 8 40
def blank : Delay.Case :=
  ⟨{Reliance.Trial.sent with filing:=Call.prescribed},100,none,.ordinary,[],Call.amended,11,
   [old,Unified.eight],{},⟨5,8,3,⟨16,1⟩,true⟩,[tooLate],.yes,.yes⟩
def seal (a : Delay.Case) := {a with marks:=[Issuance.sealed (paper a)]}
def x := seal blank
def t : Moment := ⟨19,9⟩
def due (a : Delay.Case) (u := Review.Clock.common) := report a t .different u
def suit : Demand := ⟨⟨17,2⟩,5,8,1,3,.money 1,100⟩
def title : Judgment := ⟨suit,⟨18,1⟩,.yes,100⟩
def full := {x with paid:=[Ledger.money 13 16 2 8 100]}
theorem authority :
    due x=some (⟨12,16⟩,true,some 100,40,.delay) ∧
    due x .reviewOnly=some (⟨12,16⟩,true,some 100,40,.noDate) ∧
    due {x with days:=some 8}=none ∧
    due (seal {x with days:=some 8})=some (⟨12,19⟩,true,some 100,40,.openPeriod) ∧
    due full=some (⟨12,16⟩,true,some 100,100,.paidInTime) ∧
    due {x with paid:=[Ledger.money 13 16 0 8 100]}=none ∧
    due {x with request:={Call.amended with requested:=101}}=none ∧
    due {x with limit:=.additional 80}=none ∧ due {x with noPause:=.unknown}=none := by
  repeat' first | apply And.intro | rfl

theorem court :
    protect x .different ⟨17,2⟩=some suit ∧
    enforce x .different t title=some (60,60) ∧
    enforce x .different ⟨18,0⟩ title=none ∧
    enforce x .different t {title with awarded:=101}=none ∧
    enforce x .different t {title with inForce:=.unknown}=none ∧
    enforce x .different t {title with suit:={suit with original:=9}}=none ∧
    enforce x .different t {title with suit:={suit with respondent:=2}}=none ∧
    protect full .different t=none := by
  repeat' first | apply And.intro | rfl

def place : Overdue.Forum := ⟨1,.individual 7⟩


def papers : Overdue.PublicationFile.Papers :=
  ⟨⟨place,1,20,⟨16,1⟩,.yes⟩,⟨place,[⟨7,true,.retailDeposit,1,17,19,17,1825000⟩],none⟩⟩
def loss : Overdue.Period.Damage.Proof :=
  ⟨debt x,⟨17,0⟩,23,⟨24,5,8,1,3,⟨18,4⟩,true,1,160⟩,⟨19,1⟩⟩
def data : Data := ⟨23,22,fun _ => .yes,papers,fun _ => 365,365,some loss,.yes⟩
def quote (a : Delay.Case) (d := data) (u := Reach.broad) (b := Blame.absence) :=
  figure a t .different d u b
def price (a : Obligations.IndependentGuarantee.LiabilityLimit) (u := Reach.broad) (b := Blame.absence) :=
  quote (seal {x with limit:=a}) data u b

theorem days :
    quote full=some (0,some (0,none,some 0)) ∧
    quote x=some (60,some (130,some 30,some 160)) ∧
    quote x {data with proof:=none}=some (60,some (130,none,some 130)) ∧
    quote x {data with proof:=some {loss with finding:=25}}=some (60,some (130,none,some 130)) ∧
    quote x {data with noPenalty:=.unknown}=some (60,none) ∧
    quote x {data with rates:={papers with rates:=⟨place,[],none⟩}}=some (60,none) := by
  repeat' first | apply And.intro | rfl

theorem caps :
    price (.additional 120)=some (60,some (130,some 30,some 120)) ∧
    price (.includingPrincipal 120)=some (60,some (130,some 30,some 20)) ∧
    price (.additional 10) .literal .intent=some (60,some (130,some 30,some 10)) ∧
    price (.additional 10) .broad .intent=some (60,some (130,some 30,some 160)) ∧
    price (.additional 10) .broad .unsettled=some (60,some (130,some 30,none)) ∧
    price .interpretationRequired=some (60,some (130,some 30,none)) := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Ceiling.Delay.Trial
