import Dogma.PartnerDealCash
import Dogma.PartnerDealThing

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
namespace Dogma.PartnerDeal.Tests
open Secondary Secondary.Means.Instant Secondary.Means.Instant.Presentation.Members
open Secondary.Capital (Entry)

def atDay (n : Nat) : Moment := ⟨n,0⟩
def cut : Moment := ⟨6,5⟩
def first : Title :=
  ⟨{b:=⟨7,17,81,.agreement,2,1,.doAct,.money 1,100⟩,term:=.on (atDay 2)},atDay 1,.yes⟩
def second : Title := {first with claim:={first.claim with b:={first.b with deal:=18}}}

def cover (a : Title) (p : Person) (n := a.b.units) : Cover :=
  {link:=⟨a.b,p,n,atDay 1,.statute,true⟩}

def history (a : Title) (i n r : Nat) : History :=
  ⟨⟨i,a.b.deal,atDay 3,⟨2,1,a.b.key,n,some (atDay 5)⟩⟩,
    some ⟨i+1,a.b.deal,atDay 4,⟨i,2,1,r,some ⟨4,2⟩⟩⟩⟩

def received (a : Title) (i p n : Nat) (t : Moment) : Entry :=
  ⟨i,a.b.deal,t,⟨a.b.key,p,a.b.creditor,a.b.object,n⟩⟩
def mark (e : Entry) : Receipts.Attribution := ⟨e,e.time,.yes⟩
def co := received first 31 2 40 ⟨2,1⟩
def part (n : Nat) := received first 32 3 n ⟨6,2⟩

def book (n : Nat) : Book :=
  ⟨2,[3,4,5],[first,second],[cover first 3,cover first 4,cover second 4],
    [history first 11 60 60,history second 21 100 100],[co,part n],[mark (part n)],.yes⟩

def send (a : Title) (i n : Nat) (p := 4) (t := cut) : Presentation.Demand :=
  ⟨41,a.b.deal,t,⟨1,p,a.b.key,i,1,n⟩⟩
def resources (a : Title) (t := cut) (n := 0) : Sources :=
  ⟨⟨⟨66,2,1,a.b.key,a.b.deal,1,t,.yes⟩,⟨66,2,1,t,n⟩⟩,none⟩
def check (b : Book) (n : Nat) (p := 4) (t := cut) :=
  cash {} b (send first 11 n p t) (resources first t)
def asked (n : Nat) := send first 11 n

theorem twoDeals :
    first.b.key=second.b.key ∧ first.b.deal≠second.b.deal ∧
    check (book 60) 1=some ⟨⟨100,0,0⟩,.no⟩ ∧
    cash {} (book 60) (send second 21 100) (resources second)=some ⟨⟨0,100,0⟩,.yes⟩ ∧
    cash {} (book 60) (send second 21 1 3) (resources second)=none ∧
    check (book 50) 10=some ⟨⟨90,10,0⟩,.yes⟩ ∧
    check (book 50) 11=some ⟨⟨90,10,0⟩,.no⟩ ∧
    check (book 50) 11 3=check (book 50) 11 ∧
    check (book 61) 1=some ⟨⟨100,0,1⟩,.no⟩ ∧
    sheet (book 61) first cut=[⟨co,40⟩,⟨part 61,60⟩] ∧
    sheet (book 61) second cut=[] := by
  refine ⟨rfl,by decide,?_⟩
  repeat' first | apply And.intro | rfl

def case17 : Case := ⟨first,cover first 4,history first 11 60 60,atDay 2⟩
def instruction : Instruction := ⟨66,17,2,1,7,1,cut,10,true,0⟩

theorem witness :
    Ready (book 50) (asked 10) (resources first) case17 none ∧
    window case17 (fromCash (asked 10))=opening (book 50) case17 (fromCash (asked 10)) ∧
    emptyAttempt first.b (resources first).bank cut
      (account (book 50) first cut).openAmount instruction=true ∧
    emptyAttempt first.b (resources first).bank cut 10 {instruction with deal:=18}=false ∧
    emptyAttempt first.b (resources first).bank cut 10 {instruction with time:=atDay 5}=false :=
  ⟨⟨(selected ..).mp rfl,(located ..).mp rfl⟩,rfl,rfl,rfl,rfl⟩

def after (n : Nat) : Book :=
  {book n with letters:=[history first 11 100 100,history second 21 100 100],
               tape:=[{co with time:=⟨6,1⟩},part n]}

theorem bothLater :
    check (after 60) 1=some ⟨⟨100,0,0⟩,.no⟩ ∧
    check (after 50) 10=some ⟨⟨90,10,0⟩,.yes⟩ ∧
    check (after 50) 11=some ⟨⟨90,10,0⟩,.no⟩ ∧
    cash {} (after 60) (send second 21 100) (resources second)=some ⟨⟨0,100,0⟩,.yes⟩ := by
  repeat' first | apply And.intro | rfl

def switched : Book := {book 60 with tape:=[co,{part 60 with deal:=18}]}
def counter : Title :=
  {second with claim:={second.claim with b:={second.b with creditor:=2,debtor:=1}}}
def pair : Book :=
  {book 50 with debts:=[first,counter],grounds:=[cover first 4],letters:=[history first 11 60 60]}


theorem attacks :
    rows switched first cut=[co] ∧ check switched 1=none ∧
    check pair 1=none ∧
    cash {} pair (asked 1) {resources first with other:=some (17,7)}=none ∧
    cash {} pair (asked 1) {resources first with other:=some (18,7)} =
      some ⟨⟨90,10,0⟩,.no⟩ := by
  repeat' first | apply And.intro | rfl

def single : Book := {book 50 with grounds:=[cover first 4]}
def limited : Book := {book 50 with grounds:=[cover first 3 55,cover first 4]}

theorem persons :
    check single 10=some ⟨⟨90,10,0⟩,.yes⟩ ∧
    check single 1 3=none ∧ check single 1 5=none ∧
    cash {} single (send second 21 1) (resources second)=none ∧
    check {single with members:=[3,5]} 1=none ∧
    check {single with grounds:=[cover second 4]} 1=none ∧
    check {single with grounds:=[cover first 4,cover first 4]} 1=none ∧
    check {single with debts:=[first,first]} 1=none ∧
    check {single with grounds:=[{cover first 4 with untilTime:=some cut}]} 1=none ∧
    check {single with grounds:=[{link:={(cover first 4).link with opened:=atDay 7}}]} 1=none ∧
    check {single with grounds:=[{link:={(cover first 4).link with basis:=.benefit}}]} 1=none ∧
    check limited 5 3=some ⟨⟨90,10,0⟩,.yes⟩ ∧
    check limited 6 3=some ⟨⟨90,10,0⟩,.no⟩ ∧
    check limited 10 4=some ⟨⟨90,10,0⟩,.yes⟩ := by
  repeat' first | apply And.intro | rfl

def checkLetter (d : Presentation.Demand) := cash {} (book 50) d (resources first)
def change (h : History) := {book 50 with letters:=[h]}
def full := history first 11 60 60
def badAnswer (f : Answer → Answer) := change {full with answer:=full.answer.map f}

theorem addressTest :
    checkLetter (asked 10)=some ⟨⟨90,10,0⟩,.yes⟩ ∧ checkLetter (asked 0)=none ∧
    checkLetter {asked 1 with deal:=18}=none ∧
    cash {} (book 50) (send second 11 1) (resources second)=none ∧
    checkLetter {asked 1 with what:={(asked 1).what with debt:=8}}=none ∧
    checkLetter {asked 1 with what:={(asked 1).what with principalCall:=21}}=none ∧
    checkLetter {asked 1 with what:={(asked 1).what with sender:=5}}=none ∧
    checkLetter {asked 1 with what:={(asked 1).what with currency:=2}}=none ∧
    checkLetter {asked 1 with uid:=32}=none ∧
    checkLetter {asked 1 with uid:=11}=none ∧
    check (change {full with request:={full.request with time:=atDay 1}}) 1=none ∧
    check (change {full with request:={full.request with
      what:={full.request.what with debtor:=3}}}) 1=none ∧
    check (badAnswer fun r => {r with deal:=18}) 1=none ∧
    check (badAnswer fun r => {r with what:={r.what with toId:=21}}) 1=none ∧
    check (badAnswer fun r => {r with what:={r.what with fromParty:=4}}) 1=none ∧
    check (change (history first 11 61 61)) 1=none := by
  repeat' first | apply And.intro | rfl

def silence := change {full with answer:=none}
def firstCut : Moment := ⟨6,1⟩
def lastRow := received first 33 4 11 ⟨6,4⟩
def third := {book 50 with tape:=[co,part 50,lastRow],marks:=[mark (part 50),mark lastRow]}

theorem timeline :
    check silence 60 4 (atDay 5)=some ⟨⟨40,60,0⟩,.no⟩ ∧
    check silence 60 4 ⟨5,1⟩=some ⟨⟨40,60,0⟩,.yes⟩ ∧
    check (book 50) 60 4 ⟨4,1⟩=some ⟨⟨40,60,0⟩,.no⟩ ∧
    check (book 50) 60 4 ⟨4,2⟩=none ∧
    check (book 50) 60 4 ⟨4,3⟩=some ⟨⟨40,60,0⟩,.yes⟩ ∧
    check (book 60) 60 4 firstCut=some ⟨⟨40,60,0⟩,.yes⟩ ∧
    check (book 60) 1 4 ⟨6,2⟩=none ∧
    check (book 60) 1 4 ⟨6,3⟩=some ⟨⟨100,0,0⟩,.no⟩ ∧
    check third 10 4 ⟨6,3⟩=some ⟨⟨90,10,0⟩,.yes⟩ ∧
    check third 11 3 ⟨6,3⟩=some ⟨⟨90,10,0⟩,.no⟩ ∧
    check third 1 3=some ⟨⟨100,0,1⟩,.no⟩ ∧ check third 1 3=check third 1 4 ∧
    check (change (history first 11 60 10)) 10 4 firstCut=some ⟨⟨40,60,0⟩,.yes⟩ ∧
    check (change (history first 11 60 10)) 11 4 firstCut=some ⟨⟨40,60,0⟩,.no⟩ ∧
    check (change (history first 11 60 10)) 10=some ⟨⟨90,10,0⟩,.unknown⟩ := by
  repeat' first | apply And.intro | rfl

def notes (xs : List Receipts.Attribution) := check {book 60 with marks:=xs} 1
def changed (e : Entry) :=
  check {book 60 with tape:=[co,e],marks:=[mark e]} 1
def another := received second 33 3 12 ⟨6,3⟩
def mixed := {book 50 with tape:=[co,part 50,another],marks:=[mark (part 50),mark another]}

theorem receipts :
    check {book 50 with full:=.unknown} 1=none ∧
    notes []=none ∧ notes [{mark (part 60) with toward:=.unknown}]=none ∧
    notes [mark (part 60),{mark (part 60) with toward:=.no}]=none ∧
    notes [{mark (part 60) with atTime:=⟨6,6⟩}]=none ∧
    notes [{mark (part 60) with atTime:=⟨6,1⟩}]=none ∧
    notes [{mark (part 60) with atTime:=cut}]=some ⟨⟨100,0,0⟩,.no⟩ ∧
    notes [mark (part 60),mark (part 60)]=notes [mark (part 60)] ∧
    notes [mark (part 60),{mark co with toward:=.no}]=none ∧
    notes [mark (part 59)]=none ∧
    changed {part 60 with uid:=31}=none ∧
    changed {part 60 with what:={(part 60).what with giver:=7}}=none ∧
    changed {part 60 with what:={(part 60).what with recipient:=4}}=none ∧
    changed {part 60 with what:={(part 60).what with object:=.money 2}}=none ∧
    changed {part 60 with what:={(part 60).what with forKey:=8}}=some ⟨⟨40,60,0⟩,.yes⟩ ∧
    check mixed 10=some ⟨⟨90,10,0⟩,.yes⟩ ∧
    cash {} mixed (send second 21 88) (resources second)=some ⟨⟨12,88,0⟩,.yes⟩ ∧
    cash {} mixed (send second 21 89) (resources second)=some ⟨⟨12,88,0⟩,.no⟩ := by
  repeat' first | apply And.intro | rfl

def withCounter := {resources first with other:=some (18,7)}
def reduced := received counter 33 1 96 ⟨6,3⟩
def paidOther := {pair with tape:=[co,part 50,reduced]}
def right (r : Evidence) := {pair with debts:=[first,{counter with right:=r}]}

theorem sources :
    cash {} pair (asked 1) withCounter=some ⟨⟨90,10,0⟩,.no⟩ ∧
    cash {} (right .no) (asked 10) withCounter=some ⟨⟨90,10,0⟩,.yes⟩ ∧
    cash {} (right .unknown) (asked 10) withCounter=some ⟨⟨90,10,0⟩,.unknown⟩ ∧
    cash {} (right .conflict) (asked 10) withCounter=some ⟨⟨90,10,0⟩,.conflict⟩ ∧
    cash {} paidOther (asked 6) withCounter=some ⟨⟨90,10,0⟩,.yes⟩ ∧
    cash {} paidOther (asked 7) withCounter=some ⟨⟨90,10,0⟩,.no⟩ ∧
    cash {treatment:=.exhaust} paidOther (asked 6) withCounter=some ⟨⟨90,10,0⟩,.no⟩ ∧
    cash {treatment:=.complete} paidOther (asked 7) withCounter=some ⟨⟨90,10,0⟩,.yes⟩ ∧
    cash {} (book 50) (asked 10) (resources first cut 0)=some ⟨⟨90,10,0⟩,.yes⟩ ∧
    cash {} (book 50) (asked 1) (resources first cut 10)=some ⟨⟨90,10,0⟩,.no⟩ ∧
    cash {} (book 50) (asked 1) (resources second)=none ∧
    cash {} (book 50) (asked 1) (resources first firstCut)=none := by
  repeat' first | apply And.intro | rfl

def art : Title := {first with claim:={first.claim with b:={first.b with object:=.thing 91,units:=1}}}
def sale : Book :=
  {book 50 with debts:=[art],grounds:=[cover art 3,cover art 4],
                letters:=[history art 11 1 1],tape:=[],marks:=[]}
def request : Writ := ⟨41,17,cut,⟨7,11,⟨1,4,.doAct,.thing 91,1⟩⟩⟩
def painting : Division := ⟨.preserveBoth,⟨true,false,false,.silent,false⟩⟩
def hand := received art 32 3 1 ⟨6,2⟩
def handed (e : Entry) := {sale with tape:=[e],marks:=[mark e]}
def askThing (o : Object) (n : Nat) :=
  {request with what:={request.what with body:={request.what.body with object:=o,quantity:=n}}}

theorem inKind :
    transfer painting sale request=some true ∧
    transfer {painting with rule:=.loseBoth} sale request=none ∧
    transfer painting sale (askThing (.thing 92) 1)=none ∧
    transfer painting sale (askThing (.money 1) 1)=none ∧
    transfer painting sale (askThing (.thing 91) 2)=none ∧
    transfer painting sale {request with deal:=18}=none ∧
    transfer painting sale {request with what:={request.what with
      body:={request.what.body with against:=5}}}=none ∧
    cash {} sale (asked 1) (resources first)=none ∧
    transfer painting (handed hand) {request with time:=firstCut}=some true ∧
    transfer painting (handed hand) request=some false ∧
    transfer painting (handed {hand with deal:=18}) request=some true ∧
    transfer painting (handed {hand with what:={hand.what with object:=.money 1}}) request=none ∧
    transfer painting (handed {hand with what:={hand.what with units:=2}}) request=none ∧
    transfer painting (handed {hand with what:={hand.what with giver:=2}}) request=some false := by
  repeat' first | apply And.intro | rfl

end Dogma.PartnerDeal.Tests
