import Dogma.DenialAfterSuit
import Dogma.BankNegativeSerial
set_option autoImplicit false
set_option maxHeartbeats 11000000
set_option maxRecDepth 32000
namespace Dogma.Guarantee.BankNegative.After.Probe
open Ceiling.Delay.Trial (x)
open Trial (w terms)
def first : Entry :=
  ⟨{x.request with requested:=60,main:={x.request.main with demand:=9}},
   x.stamps.map fun a => {a with demand:=9},⟨5,9,3,⟨15,1⟩,true⟩⟩
def sixty := Ledger.money 71 15 2 9 60
def book (yes : Bool) (atBank : Moment) (es : Ledger.History) : Book :=
  ⟨{x with request:={x.request with requested:=40},chosen:=⟨5,8,3,atBank,yes⟩,paid:=sixty::es},some first⟩
def part (n := 38) := Ledger.money 72 18 1 8 n
def add (n : Nat) := Ledger.money 73 18 3 8 n
def cut : Moment := ⟨18,2⟩
def nextPos : Moment := ⟨18,3⟩
def late (n : Nat) := book false cut [part 38,add n]
def suit : Ceiling.Delay.Demand := ⟨cut,5,8,1,3,.money 1,2⟩
def title : Ceiling.Delay.Judgment := ⟨suit,nextPos,.yes,2⟩
def atEnd (n : Nat) := execution (late n) nextPos .different title

theorem balance :
    BankNegative.review (late 2) cut .different=none ∧
    review (late 2) cut .different=some ⟨w,2,true,true⟩ ∧
    claim (late 2) cut .different=some suit ∧
    execution (late 2) cut .different title=none ∧
    atEnd 1=some 1 ∧ atEnd 2=some 0 ∧ atEnd 3=none ∧
    claim (late 2) nextPos .different=none ∧
    review (late 2) nextPos .different=some ⟨w,0,true,true⟩ ∧
    spent (late 2).x nextPos=100 := by
  repeat' first | apply And.intro | rfl

def satisfied := book false cut [part 40]
def normal := book true ⟨15,3⟩ [Ledger.money 72 16 1 8 40]
def ordered (d : Moment) := book false d [part 38,add 2]

theorem orderMatters :
    review satisfied cut .different=some ⟨w,0,false,true⟩ ∧
    claim satisfied cut .different=none ∧
    review (ordered ⟨18,0⟩) cut .different=some ⟨w,2,true,true⟩ ∧
    review (ordered ⟨18,1⟩) cut .different=none ∧
    review (book false cut [Ledger.money 72 7 1 8 38]) cut .different=none ∧
    review (book false cut [part 38,{add 2 with uid:=72}]) nextPos .different=none ∧
    review normal cut .different=some ⟨w,0,false,false⟩ ∧
    (review normal cut .different).bind (fun s => extra normal cut s terms)=some zero := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.BankNegative.After.Probe
