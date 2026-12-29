import Dogma.LoanClosingBook
import Dogma.LoanInsteadTests

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
namespace Dogma.Substitute.Receipt.Closing.Tests
open Bilateral (primary)
open Bilateral.History.Trial (start)
open Loan.Trials (r)

def received : Moment := ⟨8,1⟩
def prior : Moment := ⟨8,0⟩
def choose (o : Object) (n : Nat) : File :=
  let e := {r.trace.receipt with what:={r.trace.receipt.what with object:=o,units:=n}}
  let t := {r.offer with asset:=o,count:=n}
  {r with offer:=t,library:=[t],trace:=⟨{e with time:=⟨4,5⟩},600,e⟩}

def paper := choose (.right 31) 1
def coins := choose (.money 1) 31
def old : Cession.Right :=
  ⟨⟨31,17,21,.agreement,2,10,.doAct,.money 1,53⟩,.ordinary,⟨⟨20,1⟩,some 11,some 12⟩⟩
def deal : Assignment :=
  ⟨old,⟨14,17,31,2,10,20,received⟩,⟨10,20,true,true,53⟩,{},⟨false,false,0,⟨false,false⟩,none,⟨false,false⟩⟩⟩
def sameClaim := {old.b with creditor:=20}
def independent := {primary with key:=91,units:=16,source:=33}
def book := [primary,old.b,independent]
def next := [sameClaim,independent]
def audit (t : Moment) := inspect start paper (some deal) t
def change (x : Assignment) := inspect start paper (some x) received

theorem dates :
    audit ⟨1,0⟩=none ∧
    audit ⟨4,2⟩=some ⟨false,none,some primary,some old.b⟩ ∧
    audit ⟨4,3⟩=some ⟨true,none,some primary,some old.b⟩ ∧
    audit ⟨4,5⟩=audit prior ∧ audit prior=some ⟨true,none,some primary,some old.b⟩ ∧
    audit received=some ⟨true,some received,none,some sameClaim⟩ ∧
    audit ⟨9,1⟩=audit received ∧
    inspect start {paper with domestic:=false} (some deal) received=audit received ∧
    records paper=true ∧ read primary paper received=none ∧
    Loan.check start paper received=none ∧ inspect start paper none received=none := by
  repeat' first | apply And.intro | rfl

theorem ledger :
    post start paper (some deal) prior book [independent]=some book ∧
    post start paper (some deal) received book [independent]=some next ∧
    post start paper (some deal) received next [independent]=none ∧
    post start paper (some deal) received [primary,sameClaim,independent] [independent]=none ∧
    post start paper (some deal) received [primary,old.b,sameClaim] [sameClaim]=none ∧
    post start paper (some deal) received [primary,old.b,primary] [primary]=none ∧
    post start r none prior [primary,independent] [independent]=some [primary,independent] ∧
    post start r none received [primary,independent] [independent]=some [independent] ∧
    post start coins none received [primary,independent] [independent]=some [independent] ∧
    primary.direct coins.trace.receipt=true ∧
    inspect start {coins with domestic:=false} none received=
      some ⟨true,some received,none,none⟩ ∧
    inspect start r none prior=some ⟨true,none,some primary,none⟩ ∧
    inspect start r none received=some ⟨true,some received,none,none⟩ := by
  repeat' first | apply And.intro | rfl

theorem linked :
    change {deal with move:={deal.move with date:=prior}}=none ∧
    change {deal with move:={deal.move with id:=888}}=none ∧
    change {deal with right:={old with b:={old.b with source:=14}}}=none ∧
    change {deal with right:={old with b:={old.b with source:=1}}}=none ∧
    change {deal with right:={old with char:=.bodily}}=none ∧
    change {deal with move:={deal.move with key:=32}}=none ∧
    change {deal with bargain:={deal.bargain with quantity:=52}}=none ∧
    change {deal with bargain:={deal.bargain with willTake:=false}}=none ∧
    inspect start (choose (.right 32) 1) (some deal) received=none ∧
    inspect start (choose (.right 31) 53) (some deal) received=none ∧
    inspect start {paper with votes:=[⟨10,600⟩]} (some deal) received=none := by
  repeat' first | apply And.intro | rfl

def consent (u : Moment) :=
  change {deal with facts:={essential:=true,approvals:=[⟨deal.move,2,u,false⟩]}}
def diverted := {deal with move:={deal.move with next:=40},bargain:={deal.bargain with toParty:=40}}
def foreign := {deal with move:={deal.move with old:=40},bargain:={deal.bargain with fromParty:=40},right:={old with b:={old.b with creditor:=40}}}
def sameNumber := {deal with move:={deal.move with key:=8},right:={old with b:={old.b with key:=8}}}

theorem boundary :
    authorize diverted=true ∧ change diverted=none ∧
    authorize foreign=true ∧ change foreign=none ∧
    authorize sameNumber=true ∧ inspect start (choose (.right 8) 1) (some sameNumber) received=none ∧
    change {deal with facts:={essential:=true}}=none ∧
    consent prior=audit received ∧ consent received=audit received ∧ consent ⟨8,2⟩=none ∧
    change {deal with terms:={deal.terms with ban:=true}}=none ∧
    change {deal with facts:={ban:=true}}=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Substitute.Receipt.Closing.Tests
