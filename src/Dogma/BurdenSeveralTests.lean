import Dogma.BurdenSeveralBridge
import Dogma.PluralOneTests
import Dogma.LossRationalTests

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
namespace Dogma.Plural.BurdenSeveral.Tests
open External.Schedule ShareBack Fraction Insolvent
open Active.Trials (wire)
open Expense.Tests (tri)

def two (p:=10) (n:=7) (c:=tri 12) : Expense.Request :=
  ⟨External.Tests.hist c [wire 31 20 5 10 2,wire 32 21 n 10 4 p],10,20,.yes,.yes,[],[]⟩
def paid := two 10
def endOf : Against.Timeline.Later.End :=
  ⟨12,⟨11,1⟩,.yes,95,⟨95,12,⟨11,3⟩,.liquidation,.yes,⟨11,4⟩,.unknown⟩,.yes,.yes,.yes⟩
def cut : Moment := ⟨11,5⟩
def trial (r : Expense.Request) : Dossier := ⟨r,endOf,cut,cut,[]⟩
def a := trial paid
def view (b : Dossier) (p:=11) :=
  (check b p).map fun l => (l.gone,l.whole,Rational.remains l,l.parts.extra)
def move (i p n : Nat) (q:=10) : Passive.Step :=
  ⟨100+i,17,⟨11,i⟩,⟨7,.paid p q (.money 1) n⟩⟩
def x := move 2 12 1
def y := move 4 11 2
def proof (e : Passive.Step) (r:=paid) : Receipt := ⟨Expense.duty r,e,cut,.yes⟩
def rows (es : List Passive.Step) (ws : List Receipt) (r:=paid) : Dossier :=
  {trial r with r:={r with internal:=es},receipts:=ws}
def both := rows [x,y] [proof x,proof y]
def twelve : Sheet := ⟨[10,11],⟨12,3⟩,⟨12,3⟩,⟨12,6⟩,⟨12,2⟩⟩

theorem split :
    Expense.initial paid 12=some ⟨12,3⟩ ∧ Expense.initial paid 11=some ⟨12,3⟩ ∧
    watch paid.x 12 21 (External.Portion.receiver 20)=some 5 ∧
    watch paid.x 12 21 (External.Portion.receiver 21)=some 7 ∧
    External.Schedule.balance paid.x 12 21=some 0 ∧
    divide a=some twelve ∧ divide (trial Expense.Tests.r)=some twelve ∧
    burden a 10=some ⟨12,2⟩ ∧ burden a 11=some ⟨12,2⟩ ∧
    claim a 11=some ⟨12,2⟩ ∧ claim a 10=none ∧ claim a 12=none ∧
    burden a 12=none ∧ check a 20=none ∧ check a 21=none ∧ check a 13=none ∧
    divide (trial {paid with holder:=21})=divide a ∧
    divide (trial {paid with holder:=22})=none := by
  repeat' first | apply And.intro | rfl

theorem exactTable (p n : Nat) :
    (p,n)∈(survive (equalTable (Expense.names paid) 4) 10 ⟨12,0,true⟩).getD [] ↔
      p≠10 ∧ burden a p=some ⟨12,2⟩ ∧ n=6 :=
  integerRows (a:=a) (z:=twelve) (u:=4) (v:=2) rfl rfl rfl p n

def seven := two 10 9 (tri 7 2)
def sevenBack := rows [x,y] [proof x seven,proof y seven] seven

theorem fractions :
    divide both=some ⟨[10,11],⟨12,3⟩,⟨9,3⟩,⟨9,6⟩,⟨11,2⟩⟩ ∧
    view both=some (⟨9,3⟩,⟨11,2⟩,⟨7,2⟩,0) ∧
    burden both 10=some ⟨11,2⟩ ∧ claim both 10=none ∧
    Expense.creditedAll seven=some 14 ∧ Expense.initial seven 12=some ⟨7,3⟩ ∧
    view (trial seven)=some (⟨7,3⟩,⟨7,2⟩,⟨7,2⟩,0) ∧
    divide sevenBack=some ⟨[10,11],⟨7,3⟩,⟨4,3⟩,⟨4,6⟩,⟨6,2⟩⟩ ∧
    view sevenBack=some (⟨4,3⟩,⟨6,2⟩,⟨2,2⟩,0) ∧
    view (rows [move 4 11 4] [proof (move 4 11 4) seven] seven)=
      some (⟨7,3⟩,⟨7,2⟩,⟨0,2⟩,1) ∧
    claim (rows [move 4 11 4] [proof (move 4 11 4) seven] seven) 11=none ∧
    view (rows [move 2 11 4] [proof (move 2 11 4) seven] seven)=none ∧
    view (rows [move 2 12 3] [proof (move 2 12 3) seven] seven)=none ∧
    view (rows [move 2 12 4] [proof (move 2 12 4)])=
      some (⟨0,3⟩,⟨8,2⟩,⟨8,2⟩,0) := by
  repeat' first | apply And.intro | rfl

def groupSize (xs : List Person) (n : Nat) :=
  let c := tri n
  let d := c.atDebt.debt
  let f := d.file
  let b := {d with file:={f with group:={f.group with payers:=⟨10,xs⟩}}}
  two 10 (n-5) {c with atDebt:={c.atDebt with debt:=b}}
def oneLeft := groupSize [12] 7
def fourLeft := groupSize [11,12,13,14] 13
def example99 := groupSize [11,12] 1200

theorem counts :
    divide (trial oneLeft)=some ⟨[10],⟨7,2⟩,⟨7,2⟩,⟨7,2⟩,⟨7,1⟩⟩ ∧
    claim (trial oneLeft) 10=none ∧ check (trial oneLeft) 12=none ∧
    divide (trial fourLeft)=some ⟨[10,11,13,14],⟨13,5⟩,⟨13,5⟩,⟨13,20⟩,⟨13,4⟩⟩ ∧
    claim (trial fourLeft) 14=some ⟨13,4⟩ ∧
    divide (trial (groupSize [11,12,11] 12))=none ∧
    divide (trial example99)=some ⟨[10,11],⟨1200,3⟩,⟨1200,3⟩,⟨1200,6⟩,⟨1200,2⟩⟩ ∧
    (claim (trial example99) 11).bind Ratio.integer=some 600 ∧
    (burden (trial example99) 10).bind Ratio.integer=some 600 := by
  repeat' first | apply And.intro | rfl

def ended (e : Windup.Entry) := {a with endOf:={endOf with closing:=e}}
def opening (t : Moment) := {a with endOf:={endOf with openAt:=t}}
def asKnown (c s : Moment) := {a with cut:=c,seen:=s}
def single (i : Nat) := rows [move i 12 1] [proof (move i 12 1)]
theorem datesMatter :
    divide (asKnown ⟨11,2⟩ cut)=none ∧ divide (asKnown ⟨11,3⟩ ⟨11,3⟩)=none ∧
    divide (asKnown ⟨11,3⟩ ⟨11,4⟩)=some twelve ∧ divide (asKnown cut ⟨11,4⟩)=none ∧
    divide (opening paid.x.asOf)=none ∧ divide (opening endOf.closing.when)=none ∧
    divide (ended {endOf.closing with id:=96})=none ∧
    divide (ended {endOf.closing with entity:=11})=none ∧
    divide (ended {endOf.closing with kind:=.starting})=none ∧
    divide (ended {endOf.closing with proof:=.conflict})=none ∧
    divide (ended {endOf.closing with known:=⟨11,2⟩})=none ∧
    divide {a with endOf:={endOf with noSpecial:=.no}}=none ∧
    divide {a with endOf:={endOf with bankruptcy:=.unknown}}=none ∧
    divide {a with endOf:={endOf with noOtherTerms:=.unknown}}=none ∧
    divide {a with endOf:={endOf with fullLedger:=.unknown}}=none ∧
    divide (single 3)=none ∧ divide (single 4)=none ∧
    divide (rows [move 6 12 1] [])=some twelve ∧
    divide (rows [{x with time:=paid.x.asOf}] [])=none ∧
    divide (single 2)=divide both := by
  repeat' first | apply And.intro | rfl



def badRow (u : Passive.Step) := divide (rows [u] [proof x])
def badProof (w : Receipt) := divide (rows [x] [w])
def alien := {x with deal:=18}
def otherKey := {x with what:={x.what with which:=8}}
def otherCurrency : Passive.Step := {x with what:=⟨7,.paid 12 10 (.money 2) 1⟩}
def cross := {x with uid:=31}

theorem substitution :
    badRow (move 2 11 1)=none ∧ badRow (move 2 12 2)=none ∧
    badRow (move 2 12 1 11)=none ∧ badRow {x with uid:=99}=none ∧
    badRow {x with time:=⟨11,1⟩}=none ∧ badRow alien=none ∧
    badRow otherKey=none ∧ badRow otherCurrency=none ∧
    badProof {proof x with proof:=.unknown}=none ∧
    badProof {proof x with known:=⟨11,1⟩}=none ∧ badProof {proof x with known:=⟨11,6⟩}=none ∧
    badProof {proof x with duty:=trio}=none ∧
    badProof {proof x with duty:={Expense.duty paid with face:=13}}=none ∧
    divide (rows [] [proof x])=none ∧ divide (rows [x] [])=none ∧
    divide (rows [x] [proof x,proof x])=none ∧
    divide (rows [x,y] [proof y,proof x])=none ∧
    divide (rows [x,x] [proof x,proof x])=none ∧
    divide (rows [cross] [proof cross])=none ∧
    divide (rows [x,{y with uid:=x.uid}] [proof x,proof {y with uid:=x.uid}])=none ∧
    divide (rows [move 2 12 1 11] [])=divide a ∧
    divide (rows [alien] [])=divide a ∧ divide (rows [otherKey] [])=divide a ∧
    divide (rows [otherCurrency] [])=divide a ∧
    view (rows [move 2 11 1] [proof (move 2 11 1)])=some (⟨12,3⟩,⟨12,2⟩,⟨10,2⟩,0) ∧
    view (single 2)=some (⟨9,3⟩,⟨11,2⟩,⟨11,2⟩,0) := by
  repeat' first | apply And.intro | rfl

def withTerms (t : Moment) (payer:=10) (ps := [10,11,12]) :=
  let d : Contract.Deed := ⟨Expense.duty paid,payer,t,.price [(11,8),(12,0),(10,4)]⟩
  {paid with signatures:=Expense.Tests.sign d ps}
def badMoney :=
  let c := paid.x.c
  let d := c.atDebt.debt
  let f := {d.file with object:=.thing 1}
  let o := {c with atDebt:={c.atDebt with debt:={d with file:=f}}}
  {paid with x:=External.Tests.hist o [wire 31 20 12 10 2 10 (.thing 1)]}
def splitPayers := two 11

theorem guards :
    Expense.alone badMoney=true ∧ divide (trial badMoney)=none ∧
    divide (trial {paid with expense:=.unknown})=none ∧
    divide (trial {paid with full:=.conflict})=none ∧
    divide (trial {paid with x:={paid.x with complete:=.unknown}})=none ∧
    divide (trial {paid with x:={paid.x with asOf:=⟨10,3⟩}})=none ∧
    External.Schedule.balance splitPayers.x 12 21=some 0 ∧
    divide (trial splitPayers)=none ∧ divide (trial {splitPayers with payer:=11})=none ∧
    divide (trial (two 10 6))=none ∧ divide (trial (two 10 9))=divide a ∧
    divide (trial (two 10 7 (tri 12 0)))=none ∧
    Expense.initial (withTerms cut) 11=some ⟨12,3⟩ ∧
    divide (trial (withTerms cut))=none ∧ divide (trial (withTerms ⟨11,6⟩))=divide a ∧
    divide (trial (withTerms ⟨10,3⟩))=none ∧
    divide (trial (withTerms cut 10 [10,11,20]))=divide a ∧
    divide (trial (withTerms cut 11))=divide a := by
  repeat' first | apply And.intro | rfl

def demand (t : Option Nat) (proof := Evidence.yes)
    (clock := DemandTime.Clock.receipt) (effect := Active.Effect.fixed) :=
  trial {paid with x:={paid.x with
    letters:=[Active.Mail.Tests.ask 20 71 3 t proof],clock:=clock,effect:=effect}}

theorem readings :
    divide (demand (some 5))=divide a ∧
    divide (demand (some 5) .yes .presentation)=none ∧
    divide (demand (some 5) .yes .presentation .acceptance)=divide a ∧
    divide (demand (some 3))=none ∧ divide (demand (some 4))=none ∧
    divide (demand none .unknown)=none ∧
    divide (demand none .unknown .receipt .acceptance)=divide a := by
  repeat' first | apply And.intro | rfl


def recorded (w : Active.Wire) : Passive.Step :=
  ⟨w.uid,w.deal,w.time,⟨w.what.forKey,
    .paid w.what.giver w.what.recipient w.what.object w.what.units⟩⟩
def sameFile : Case :=
  {book a with origin:={origin paid with steps:=paid.x.cash.map recorded}}
def former (es : List Passive.Step) : Case :=
  let f : Entry := ⟨ShareBack.Trials.charge 12 0,10,paid.x.asOf,
    [recorded (wire 31 20 5 10 2),recorded (wire 32 20 7 10 4)]++es,.yes,.ordinary⟩
  Against.Timeline.Later.matter f endOf

theorem oldBoundary :
    sameFile.origin.b.file=Expense.duty paid ∧
    Passive.received sameFile.origin.b sameFile.origin.steps=12 ∧
    regular sameFile cut cut=true ∧ Rational.valid sameFile cut cut=false ∧
    Rational.check sameFile cut cut 11=none ∧ claim a 11=some ⟨12,2⟩ ∧
    finish (former []) cut cut=some ⟨4,0,4⟩ ∧
    Rational.check (former [x,y]) cut cut 11=some ⟨⟨9,3⟩,⟨11,2⟩,⟨4,7,0⟩⟩ := by
  repeat' first | apply And.intro | rfl

theorem matchOld (p : Person) :
    check both p=Rational.check (former [x,y]) cut cut p :=
  (rational (a:=both) (d:=former [x,y]) ((ready_iff _).mp rfl)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ ((Rational.exact ..).mp rfl) p).2

def once := trial {paid with x:={paid.x with cash:=[wire 33 21 12 10 4]}}
theorem matchCash :
    divide a=divide once ∧
    ∀ p,burden a p=burden once p ∧ check a p=check once p ∧ claim a p=claim once p :=
  routes ((ready_iff a).mp rfl) ((ready_iff once).mp rfl) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl




def paper (s : Against.Speaker) (amount:=12) (when_:=some paid.x.asOf) : Setoff.Notice :=
  let b : Bond := ⟨7,19,77,.agreement,21,10,.doAct,.money 1,12⟩
  let d : Offset.LocalKey.Document := match s with
    | .borrower => ⟨⟨36,17,⟨10,6⟩,⟨10,21,7,7,amount,when_⟩⟩,some 19⟩
    | .lender => ⟨⟨36,19,⟨10,6⟩,⟨21,10,7,7,amount,when_⟩⟩,some 17⟩
  {counter:={b:=b,term:=.on ⟨10,5⟩},document:=d,speaker:=s,
   available:=.yes,complete:=.yes,noException:=.yes,expiry:=.author}

def debtor := paper .borrower
def lender := paper .lender
def beforeOffset (u : Dossier) (ws : List Active.Wire) :=
  {u with r:={u.r with holder:=21,x:={u.r.x with cash:=ws}}}
def payFive (p:=10) := wire 31 20 5 10 2 p
def fee (n : Nat) : Active.Wire := {wire 35 10 n 10 5 21 with deal:=19}
def allOffset := beforeOffset both []
def mixed := beforeOffset both [payFive 10]
def settled (u : Dossier) (v : Setoff.Notice) := Setoff.after u v 11

theorem methods :
    mixed.r.x.cash=[payFive 10] ∧
    External.Schedule.balance mixed.r.x 10 21=some 7 ∧
    External.Schedule.balance allOffset.r.x 10 21=some 12 ∧
    settled allOffset debtor=check both 11 ∧ settled allOffset lender=check both 11 ∧
    settled mixed debtor=check both 11 ∧ settled mixed lender=check both 11 ∧
    settled mixed (paper .borrower 7)=check both 11 ∧
    Setoff.after mixed debtor 10=none ∧ Setoff.after mixed debtor 12=none ∧
    settled (beforeOffset both [payFive 10,fee 5]) debtor=check both 11 ∧
    settled (beforeOffset both [payFive 10,fee 6]) debtor=none ∧
    settled (beforeOffset both [payFive 11]) debtor=none ∧
    settled mixed (paper .borrower 6)=none ∧
    settled mixed (paper .borrower 7 none)=none ∧
    settled mixed (paper .borrower 7 (some ⟨10,10⟩))=none ∧
    settled mixed {debtor with document:={debtor.document with other:=some 17}}=none ∧
    settled mixed {debtor with document:={debtor.document with other:=none}}=none ∧
    settled mixed {debtor with counter:={debtor.counter with term:=.on ⟨11,1⟩}}=none ∧
    settled mixed {debtor with available:=.unknown}=none ∧
    settled mixed {debtor with bars:=[.agreement]}=none ∧
    settled mixed {debtor with counter:={debtor.counter with
      b:={debtor.counter.b with debtor:=20}}}=none ∧
    settled mixed {debtor with counter:={debtor.counter with
      b:={debtor.counter.b with creditor:=11}}}=none := by
  repeat' first | apply And.intro | rfl

theorem mixedForAll :
    divide both=divide (Setoff.equivalent mixed debtor 7) ∧
    ∀ p,check both p=Setoff.after mixed debtor p :=
  Setoff.compare (b:=Setoff.equivalent mixed debtor 7) rfl ((ready_iff both).mp rfl)
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl



open Against.Timeline.Tests (closure contributionBy)
def oldRows := [contributionBy 5 12 1,contributionBy 7 11 2]
def oldQ := Rational.Tests.submission 7 oldRows
def oldR : Expense.Request :=
  let c := tri 7
  let r := two 10 2 {c with atDebt:={c.atDebt with due:=⟨2,1⟩}}
  {r with
    x:={r.x with asOf:=⟨3,3⟩,cash:=[wire 31 20 5 3 1,wire 32 21 2 3 2]},
    internal:=oldRows}
def oldTrial : Dossier :=
  ⟨oldR,closure,⟨3,8⟩,⟨3,8⟩,oldRows.map (fun e => ⟨Expense.duty oldR,e,⟨3,8⟩,.yes⟩)⟩
def asPaid : Entry :=
  ⟨oldQ.a.loan,10,⟨3,3⟩,Against.Timeline.comparison oldQ ⟨3,3⟩ 7,.yes,.ordinary⟩

theorem offsetControl :
    view oldTrial=some (⟨4,3⟩,⟨6,2⟩,⟨2,2⟩,0) ∧
    ∀ p,check oldTrial p=Against.Timeline.Later.after oldQ .yes closure ⟨3,8⟩ p := by
  refine ⟨rfl,?_⟩
  exact (oldOffset (a:=oldTrial) (q:=oldQ) (own:=.yes) (f:=asPaid)
    ((ready_iff _).mp rfl) rfl rfl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    ((Rational.exact ..).mp rfl)).2.2

def hiddenWire := wire 102 10 1 11 2 12
def misplaced := trial {paid with x:={paid.x with cash:=paid.x.cash++[hiddenWire]}}
def misplacedOtherWay := rows [recorded (wire 72 20 3 10 1 11)] []

theorem differentBooks :
    Expense.initial misplaced.r 12=some ⟨12,3⟩ ∧
    Expense.initial misplacedOtherWay.r 12=some ⟨12,3⟩ ∧
    divide misplaced=none ∧ divide misplacedOtherWay=none ∧
    divide {misplaced with r:={misplaced.r with internal:=[x]},receipts:=[proof x]}=none ∧
    divide (single 2)=divide both := by
  repeat' first | apply And.intro | rfl


def separateCreditors : Expense.Request :=
  let c := paid.x.c
  let d := {c.atDebt.debt with holders:={agreed:=false}}
  two 10 7 {c with
    atDebt:={c.atDebt with debt:=d},
    owners:=some ⟨7,17,.holders,[(20,5),(21,7)],.law,true⟩}

def withClosing (p : Person) :=
  {a with endOf:={endOf with openFor:=p,closing:={endOf.closing with entity:=p}}}
def lateProof := {proof x with known:=⟨11,6⟩}
def twoReturns := rows [move 0 12 1,x] [proof (move 0 12 1),proof x]
def otherPayer :=
  trial {paid with payer:=11,x:={paid.x with cash:=[wire 31 20 5 10 2 11,wire 32 21 7 10 4 11]}}

theorem boundary :
    External.Schedule.balance separateCreditors.x 12 20=some 0 ∧
    External.Schedule.balance separateCreditors.x 12 21=some 0 ∧
    divide (trial separateCreditors)=none ∧
    divide (withClosing 10)=none ∧ divide (withClosing 14)=none ∧
    divide (withClosing 11)=some {twelve with people:=[10,12]} ∧
    claim (withClosing 11) 11=none ∧ claim (withClosing 11) 12=some ⟨12,2⟩ ∧
    claim otherPayer 11=none ∧ burden otherPayer 11=some ⟨12,2⟩ ∧
    claim otherPayer 10=some ⟨12,2⟩ ∧
    divide {rows [x] [lateProof] with seen:=⟨11,6⟩}=divide both ∧
    view twoReturns=some (⟨6,3⟩,⟨10,2⟩,⟨10,2⟩,0) ∧
    claim (rows [move 2 11 2,move 5 11 4] [proof (move 2 11 2),proof (move 5 11 4)]) 11=none ∧
    claim (rows [move 2 11 2,move 6 11 4] [proof (move 2 11 2)]) 11=some ⟨8,2⟩ ∧
    Windup.writeOff (file (book both) cut 4) .debtor cut cut .yes=some 3 := by
  repeat' first | apply And.intro | rfl

def expired := {debtor with limit:=some ⟨10,8⟩}
def priceElsewhere := beforeOffset (rows [recorded (fee 6),x,y] [proof x,proof y]) [payFive 10]
theorem secondDebt :
    settled mixed expired=check both 11 ∧
    settled mixed {expired with expiry:=.both}=none ∧
    settled mixed {lender with limit:=some ⟨10,8⟩}=none ∧
    settled mixed {debtor with complete:=.unknown}=none ∧
    settled mixed {debtor with noException:=.unknown}=none ∧
    settled priceElsewhere debtor=none ∧
    settled (beforeOffset both [payFive 10,{fee 5 with uid:=36}]) debtor=none ∧
    settled (beforeOffset both [payFive 10,{fee 5 with time:=paid.x.asOf}]) debtor=none ∧
    settled (beforeOffset both [payFive 10,{fee 6 with deal:=18}]) debtor=check both 11 ∧
    settled (Setoff.equivalent mixed debtor 7) debtor=none := by
  repeat' first | apply And.intro | rfl



def lastPayer := rows [x] [proof x oneLeft] oneLeft

theorem reductions :
    HasPayment lastPayer 12 ∧ (∀ p, claim lastPayer p=none) ∧
    HasPayment both 11 ∧ HasPayment both 12 ∧
    (∀ q, claim both 11=some q ↔ q=⟨7,2⟩) ∧
    ¬HasPayment (single 2) 11 := by
  have last : divide lastPayer=some ⟨[10],⟨7,2⟩,⟨5,2⟩,⟨5,2⟩,⟨6,1⟩⟩ := rfl
  have account : check both 11=some ⟨⟨9,3⟩,⟨11,2⟩,⟨4,7,0⟩⟩ := rfl
  have sheet : divide both=some ⟨[10,11],⟨12,3⟩,⟨9,3⟩,⟨9,6⟩,⟨11,2⟩⟩ := rfl
  refine ⟨(loss_iff last).mp (by decide),?_,(net_iff account).mp (by decide),
    (loss_iff sheet).mp (by decide),?_,?_⟩
  · intro p
    cases e : claim lastPayer p with
    | none => rfl
    | some q =>
      have m := (outstanding_iff last p q).mp e
      have ok : p≠10 := m.2.1
      exact (ok (by simpa using m.1)).elim
  · intro q
    rw [outstanding_iff sheet]
    constructor
    · rintro ⟨_,_,_,_,b,c⟩
      change q.total+4=11 at b
      exact ratio (show q.total=7 by omega) c
    · rintro rfl
      exact ⟨by decide,by decide,Nat.zero_le _,by decide,rfl,rfl⟩
  · rw [payment_iff ((ready_iff (single 2)).mp rfl)]
    exact Nat.not_lt_zero _



def requested (ls : List Active.Mail.Packet) (u := Active.Effect.fixed)
    (v := Active.Priority.first) :=
  {mixed with r:={mixed.r with x:={mixed.r.x with letters:=ls,effect:=u,priority:=v}}}
def first21 := Active.Mail.Tests.ask 21 51 3 (some 3)
def next20 := Active.Mail.Tests.ask 20 52 4 (some 4)
def confirmed := {debtor with accepted:=.yes}

theorem competing :
    settled (requested [first21,next20]) debtor=check both 11 ∧
    settled (requested [next20,first21]) debtor=check both 11 ∧
    settled (requested [first21,next20] .fixed .all) debtor=none ∧
    settled (requested [first21,next20] .acceptance .all) debtor=none ∧
    settled (requested [first21,next20] .acceptance .all) confirmed=check both 11 ∧
    settled (requested [next20]) confirmed=none ∧
    settled (requested [next20] .acceptance) debtor=none ∧
    settled (requested [next20] .acceptance) confirmed=check both 11 ∧
    settled (requested [] .acceptance) debtor=check both 11 ∧
    settled (requested [first21] .acceptance) debtor=check both 11 := by
  repeat' first | apply And.intro | rfl

end Dogma.Plural.BurdenSeveral.Tests
