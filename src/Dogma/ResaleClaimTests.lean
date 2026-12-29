import Dogma.ResaleClaim
import Dogma.ReplaceDifferenceTests
import Dogma.ReplaceTapeTests

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Dogma.Injury.Replace.ResaleClaim.Tests
open Replace.Trials (contract newDeal newPrice stop)
open Redress.Fault.Trials (day)
open Obligations.Surety (Component)

def lot (s : Sale.Terms) (n : Nat) : Lot :=
  ⟨s,n,⟨s.seller,s.buyer,[],s.origin,[⟨s.seller,s.origin⟩,⟨s.buyer,s.origin⟩]⟩⟩

def file (v : Side) (price : Nat) (n := 1) : File :=
  let a := lot ⟨4,6,contract.venue.born,2,6,81,1,price,6,7⟩ n
  { first:=a, venue:={contract.venue with claim:=goods a}, due:=day 7
    breach:=⟨owed v a,⟨8,1⟩,.missing⟩, stopped:=stop, plannedEnd:=day 20
    known:=stop, caused:=.yes, valued:=day 11, seen:=day 14
    journal:=[], market:=[newPrice 7 150], damageKey:=31, linked:=true, liable:=true }

def deal (seller buyer : Person) (price : Nat) (n := 1) : Cover :=
  ⟨lot ⟨12,17,newDeal.agreed,seller,buyer,81,1,price,16,18⟩ n,
    target contract,newDeal.known,.yes,.yes⟩

def sell := file .seller 130
def buy := file .buyer 100
def sold := deal 2 11 100
def bought := deal 11 6 130
def saleClaim (n : Nat) : Demand := ⟨2,6,.doAct,.money 1,n⟩
def amounts (v f a) := (assess v f a).map Report.additional

theorem cases150 :
    amounts .seller sell (.signed sold)=[30] ∧
    requests .agreement .seller sell sold=[saleClaim 30] ∧
    amounts .buyer buy (.signed bought)=[30] ∧
    requests .agreement .buyer buy bought=[⟨6,2,.doAct,.money 1,30⟩] ∧
    amounts .seller sell .absent=[0] ∧ amounts .buyer buy .absent=[50] ∧
    amounts .buyer buy .unknown=[] ∧
    amounts .seller {sell with market:=[newPrice 7 90]} .absent=[40] ∧
    amounts .seller {sell with market:=[newPrice 7 90]} (.signed sold)=[30] := by
  repeat' first | apply And.intro | rfl

def post (uid deal dayNo key fromPerson toPerson : Nat) (obj : Object) (n : Nat)
    (part := Component.principal) : Posting :=
  ⟨⟨uid,deal,day dayNo,⟨key,fromPerson,toPerson,obj,n⟩⟩,part⟩

def give := post 50 12 11 16 2 11 (.thing 81) 1
def cash := post 51 12 12 18 11 2 (.money 1) 100
def pay (n : Nat) := post 52 4 13 31 6 2 (.money 1) n
def book (xs : List Posting) := {sell with journal:=xs}
def done := book [give,cash]
def left (xs : List Posting) := requests .agreement .seller (book xs) sold
def stricter (xs : List Posting) := requests .performance .seller (book xs) sold

theorem performance :
    performed sell sold=false ∧ performed (book [give]) sold=false ∧
    performed (book [cash]) sold=false ∧ performed done sold=true ∧
    left []=[saleClaim 30] ∧ left [give]=[saleClaim 30] ∧ left [cash]=[saleClaim 30] ∧
    stricter []=[] ∧ stricter [give]=[] ∧ stricter [cash]=[] ∧
    stricter [give,cash]=[saleClaim 30] ∧ left [give,cash]=[saleClaim 30] ∧
    stricter [give,{cash with part:=.interest}]=[] ∧
    left [give,{cash with part:=.interest}]=[saleClaim 30] ∧
    amounts .seller done .unknown=[] := by
  repeat' first | apply And.intro | rfl

theorem witness : Facts .seller done sold ∧ Executed done sold ∧
    (balance done.breach.debt done.stopped (records done)).openAmount=130 ∧
    Redress.demand done.breach done.seen (harm .seller done sold 30)
      done.liable (records done)=some 30 := by
  have h : saleClaim 30 ∈ requests .performance .seller done sold :=
    List.mem_cons_self ..
  have q := ((requests_iff ..).mp h).1.1
  exact ⟨q,(performed_iff ..).mp rfl,(unpaid _ _ q).1,(throughRedress _ _ _ _ _ h).2.1⟩

def change (y : Cover) (t : Sale.Terms) :=
  {y with next:={y.next with unit:=t}}
def atPrice (p : Nat) := change sold {sold.next.unit with price:=p}
def byPrice (p : Nat) := amounts .seller sell (.signed (atPrice p))

theorem boundary :
    byPrice 100=[30] ∧ byPrice 129=[1] ∧ byPrice 130=[0] ∧ byPrice 160=[0] ∧
    requests .agreement .seller sell (atPrice 130)=[] ∧
    requests .agreement .seller sell (atPrice 160)=[] ∧
    amounts .buyer buy (.signed (deal 11 6 70))=[0] ∧
    gap .distance 130 160 0=30 ∧ gap .buyer 130 100 0=0 := by
  repeat' first | apply And.intro | rfl

def transfer (p : Posting) (w : Delivery) :=
  {p with entry:={p.entry with what:=w}}
def move (p : Posting) (t : Moment) := {p with entry:={p.entry with time:=t}}
def other (n : Nat) := {pay n with part:=.interest}
def debt (n : Nat) := (accounts .agreement .seller (book [pay n]) sold).map Prod.snd

theorem payments :
    left [give,cash,pay 7]=[saleClaim 23] ∧ left [give,cash,other 7]=[saleClaim 30] ∧
    left [pay 30]=[] ∧ left [pay 37]=[] ∧ debt 7=[⟨7,23,0⟩] ∧
    debt 30=[⟨30,0,0⟩] ∧ debt 37=[⟨30,0,7⟩] ∧
    left [transfer (pay 7) {(pay 7).entry.what with forKey:=99}]=[saleClaim 30] ∧
    left [transfer (pay 7) {(pay 7).entry.what with recipient:=11}]=[saleClaim 30] ∧
    left [transfer (pay 7) {(pay 7).entry.what with giver:=11}]=[saleClaim 30] ∧
    left [transfer (pay 7) {(pay 7).entry.what with object:=.money 2}]=[saleClaim 30] ∧
    left [move (pay 7) ⟨10,1⟩]=[saleClaim 30] ∧
    left [move (pay 7) ⟨10,3⟩]=[saleClaim 23] ∧
    left [move (pay 7) (day 14)]=[saleClaim 23] ∧
    left [move (pay 7) ⟨14,1⟩]=[saleClaim 30] ∧
    left [give,give]=[] ∧ left [cash,give]=[] ∧
    left [pay 7,move (other 7) (day 14)]=[] := by
  repeat' first | apply And.intro | rfl

def testSale (y : Cover) := amounts .seller sell (.signed y)
def testFile (f : File) := amounts .seller f (.signed sold)
def later (t : Moment) := change sold {sold.next.unit with concluded:=t}

theorem guards :
    testSale (deal 2 6 100)=[] ∧ testSale (deal 3 11 100)=[] ∧
    testSale {sold with comparable:=.unknown}=[] ∧
    testSale {sold with replaces:=.no}=[] ∧
    testSale {sold with against:={sold.against with key:=7}}=[] ∧
    testSale {sold with against:={sold.against with deal:=3}}=[] ∧
    testSale {sold with against:={sold.against with product:=.thing 82}}=[] ∧
    testSale (change sold {sold.next.unit with currency:=2})=[] ∧
    testSale (change sold {sold.next.unit with deal:=4})=[] ∧
    testSale (later ⟨8,1⟩)=[] ∧ testSale (later stop)=[30] ∧
    testSale (later ⟨8,3⟩)=[30] ∧ testSale {sold with known:=day 12}=[] ∧
    testFile {sell with caused:=.unknown}=[] ∧ testFile {sell with plannedEnd:=stop}=[] ∧
    testFile {sell with breach:={sell.breach with event:=⟨2,0⟩}}=[] ∧
    testFile {sell with breach:={sell.breach with event:=⟨8,3⟩}}=[] ∧
    testFile {sell with breach:={sell.breach with kind:=.none}}=[] ∧
    testFile {sell with breach:={sell.breach with kind:=.defective}}=[30] ∧
    testFile {sell with breach:={sell.breach with debt:=goods sell.first}}=[] ∧
    testFile {sell with linked:=false}=[30] ∧
    requests .agreement .seller {sell with linked:=false} sold=[] ∧
    requests .agreement .seller {sell with liable:=false} sold=[] ∧
    requests .agreement .seller {sell with damageKey:=7} sold=[] ∧
    requests .agreement .seller {sell with damageKey:=6} sold=[] := by
  repeat' first | apply And.intro | rfl

def delivered : Posting := ⟨Units.Tests.first,.principal⟩
def originalMoney := post 30 4 6 7 6 2 (.money 1) 130
def block (ps : List Posting) := {file .seller 130 4 with journal:=ps}
def batch (ps : List Posting) (n : Nat) :=
  amounts .seller (block ps) (.signed (deal 2 11 100 n))

theorem residue :
    batch [] 4=[120] ∧ batch [] 3=[] ∧ batch [originalMoney,delivered] 3=[90] ∧
    batch [originalMoney,delivered] 4=[] ∧
    batch [originalMoney,delivered] 2=[] ∧ batch [delivered] 3=[] ∧
    batch [{originalMoney with part:=.interest},delivered] 3=[] ∧
    batch [originalMoney] 4=[] ∧ batch [move delivered (day 9)] 4=[] ∧
    batch [originalMoney,{delivered with part:=.interest}] 3=[] ∧
    requests .agreement .seller (block [originalMoney,delivered]) (deal 2 11 100 3)
      =[saleClaim 90] := by
  repeat' first | apply And.intro | rfl



def previous := {file .buyer 8 4 with journal:=[delivered],market:=[newPrice 7 11]}
def repurchase := deal 11 6 11 3
theorem repeatBuyer :
    ledger previous=Units.Tests.file [Units.Tests.first] ∧
    Access.agreed (replacement repurchase)=Units.Tests.buy 3 ∧
    assess .buyer previous (.signed repurchase)=[⟨3,0,0,9,none⟩] ∧
    assess .buyer previous (.signed repurchase)=
      Units.select (Units.Tests.file [Units.Tests.first]) Trials.r (Units.Tests.buy 3)
        [newPrice 7 11] none ∧
    amounts .buyer previous (.signed (deal 11 6 6 3))=[0] ∧
    amounts .buyer previous (.signed (deal 11 6 11 4))=[] ∧
    amounts .buyer previous (.signed (deal 11 6 11 2))=[9] ∧
    assess .buyer previous (.signed (deal 11 6 11 2))=
      Units.select (Units.Tests.file [Units.Tests.first]) Trials.r (Units.Tests.buy 2)
        [newPrice 7 11] none ∧
    concretePrice .buyer previous (deal 11 6 11 2)=[] ∧
    requests .agreement .buyer previous (deal 11 6 11 2)=[] ∧
    Units.Tests.balances [Units.Tests.first] (Units.Tests.buy 2)=[(2,1,0,9)] ∧
    amounts .buyer previous (.signed (change repurchase {repurchase.next.unit with
      concluded:=⟨8,1⟩}))=[] := by
  repeat' first | apply And.intro | rfl

theorem repeatTape :
    Other.Together.Tape.Tests.read [Units.Tests.first,Other.Together.Tests.money,
      Other.Together.Tests.later]=[(7,0,1)] ∧
    Other.Together.Tape.Tests.read [Units.Tests.first,Other.Together.Tape.Tests.missing,
      Other.Together.Tests.later]=[(7,7,1)] := by
  exact ⟨rfl,rfl⟩


def unsigned := {sold with next:={sold.next with
    signatures:={sold.next.signatures with votes:=[⟨2,17⟩]}}}
def foreignCash := {cash with entry:={cash.entry with deal:=13}}
def partialCash := transfer cash {cash.entry.what with units:=99}

theorem separateSteps :
    execution sell sold=some (⟨0,1,0⟩,⟨0,100,0⟩) ∧
    execution (book [give]) sold=some (⟨1,0,0⟩,⟨0,100,0⟩) ∧
    execution (book [cash]) sold=some (⟨0,1,0⟩,⟨100,0,0⟩) ∧
    execution done sold=some (⟨1,0,0⟩,⟨100,0,0⟩) ∧
    execution (book [give,partialCash]) sold=some (⟨1,0,0⟩,⟨99,1,0⟩) ∧
    execution (book [give,foreignCash]) sold=some (⟨1,0,0⟩,⟨0,100,0⟩) ∧
    execution (book [give,{cash with part:=.interest}]) sold=some (⟨1,0,0⟩,⟨0,100,0⟩) ∧
    execution done unsigned=none ∧ amounts .seller done (.signed unsigned)=[] ∧
    left [give,partialCash]=[saleClaim 30] ∧ stricter [give,partialCash]=[] ∧
    left [give,foreignCash]=[saleClaim 30] ∧ stricter [give,foreignCash]=[] ∧
    stricter [give,cash,pay 7]=[saleClaim 23] ∧
    stricter [give,cash,other 7]=[saleClaim 30] := by
  repeat' first | apply And.intro | rfl



theorem cannotForget :
    ¬ ∃ g : List (Item Delivery) → List Demand,
        ∀ xs : List Posting, g (xs.map Posting.entry)=left xs := by
  rintro ⟨g,h⟩
  have p : g [(pay 7).entry]=[saleClaim 23] := h [pay 7]
  have q : g [(pay 7).entry]=[saleClaim 30] := h [other 7]
  have bad : [saleClaim 23]≠[saleClaim 30] := by decide
  exact bad (p.symm.trans q)



theorem wrongFilter :
    Units.select (ledger sell) rule (.agreed (replacement sold)) sell.market none=[] ∧
    assess .seller sell (.signed sold)=[⟨1,0,0,30,none⟩] ∧
    requests .agreement .seller {sell with market:=[newPrice 7 1]} sold=[saleClaim 30] ∧
    amounts .buyer {buy with market:=[{newPrice 7 150 with atTime:=⟨8,1⟩}]} .absent=[] ∧
    amounts .buyer {buy with market:=[newPrice 8 150]} .absent=[] ∧
    amounts .buyer {buy with market:=[newPrice 7 150,newPrice 7 160]} .absent=[] := by
  repeat' first | apply And.intro | rfl

end Dogma.Injury.Replace.ResaleClaim.Tests
