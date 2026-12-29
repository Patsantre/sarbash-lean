import Dogma.RefusedRemainderLinks
import Dogma.PartnerDealTests

set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 4800000
namespace Dogma.RefusedRemainder.Tests
open Secondary Secondary.Means.Instant PartnerDeal
open Secondary.Capital (Entry)
open PartnerDeal.Tests (first second cover history book mark send asked resources
  atDay cut painting sale request hand handed)
open PartnerDeal.Tests renaming received → pay




def earlierRows := [pay first 51 2 26 ⟨3,1⟩,pay first 52 2 34 ⟨4,1⟩]
def movedRows := [pay first 51 2 26 ⟨4,3⟩,pay first 52 2 34 ⟨4,4⟩]
def ending (a : Title := first) := [pay first 53 2 12 ⟨5,1⟩,pay a 54 2 8 ⟨6,2⟩]
def ledger (es : List Entry) (f := 40) (c := 100) : Book :=
  {book 1 with
    letters:=[history first 11 c f,history second 21 100 100],
    tape:=es,marks:=[]}
def early := ledger (earlierRows ++ ending)
def missing := ledger ending
def moved := ledger (movedRows ++ ending)
def lump := ledger (pay first 50 2 60 ⟨3,1⟩ :: ending)
def beforeCall := ledger (pay first 50 2 60 ⟨2,1⟩ :: ending) 40 40
def mixed := ledger (earlierRows ++ ending second)
def mainCase : Case := ⟨first,cover first 4,history first 11 100 40,atDay 2⟩
def w := fromCash (asked 1)
def ask (b : Book) (n : Nat) := assessCash {} b (asked n) (resources first)
def other (b : Book) (n : Nat) := assessCash {} b (send second 21 n) (resources second)

theorem witnesses :
    Valid early (asked 1) (resources first) mainCase none ∧
    Valid missing (asked 1) (resources first) mainCase none ∧
    Valid moved (asked 1) (resources first) mainCase none ∧
    Valid lump (asked 1) (resources first) mainCase none := by
  refine ⟨?_,?_,?_,?_⟩ <;> exact ⟨⟨(selected ..).mp rfl,(located ..).mp rfl⟩,by decide⟩

theorem dates :
    point mainCase w=⟨4,2⟩ ∧ opening early mainCase w=100 ∧
    stock early w mainCase=40 ∧ stock missing w mainCase=100 ∧ stock moved w mainCase=100 ∧
    between early first (atDay 3) (point mainCase w)=earlierRows ∧
    between early first (point mainCase w) cut=ending ∧
    unpaidNow early w mainCase=20 ∧ unpaidNow missing w mainCase=80 ∧
    unpaidNow moved w mainCase=20 := by
  repeat' first | apply And.intro | rfl


theorem threeIntervals (n : Nat) :
    ((∃ i, HistoryAt early w mainCase i n) ↔ n=20) ∧
    ((∃ i, HistoryAt missing w mainCase i n) ↔ 20 ≤ n ∧ n ≤ 40) ∧
    ((∃ i, HistoryAt moved w mainCase i n) ↔ n ≤ 20) := by
  have aux {b} (v : Valid b (asked 1) (resources first) mainCase none) :
      (∃ i, HistoryAt b w mainCase i n) ↔
      window mainCase w + unpaidNow b w mainCase - stock b w mainCase ≤ n ∧
      n ≤ min (window mainCase w) (unpaidNow b w mainCase) := by
    unfold w
    rw [feasible v.1.1,intersection_iff,and_iff_right v.2]
  rw [aux witnesses.1,aux witnesses.2.1,aux witnesses.2.2.1]
  change (20 ≤ n ∧ n ≤ 20 ↔ n=20) ∧ (20 ≤ n ∧ n ≤ 40 ↔ 20 ≤ n ∧ n ≤ 40) ∧
    (0 ≤ n ∧ n ≤ 20 ↔ n ≤ 20)
  omega

theorem allQueries (n : Nat) (pos : 0<n) :
    ask early n=some ⟨⟨80,20,0⟩,if n≤20 then .yes else .no⟩ ∧
    ask lump n=ask early n ∧
    ask missing n=some ⟨⟨20,80,0⟩,if n≤20 then .yes else if n≤40 then .unknown else .no⟩ ∧
    ask moved n=some ⟨⟨80,20,0⟩,if n≤20 then .unknown else .no⟩ := by
  have eval {b} (v : Valid b (asked 1) (resources first) mainCase none) :=
    allAmounts v rfl (by decide) {} n pos
  have a : ask early n=some ⟨⟨80,20,0⟩,band n 100 20 20⟩ := eval witnesses.1
  have b : ask lump n=some ⟨⟨80,20,0⟩,band n 100 20 20⟩ := eval witnesses.2.2.2
  have c : ask missing n=some ⟨⟨20,80,0⟩,band n 100 20 40⟩ := eval witnesses.2.1
  have m : ask moved n=some ⟨⟨80,20,0⟩,band n 100 0 20⟩ := eval witnesses.2.2.1
  refine ⟨?_,b.trans a.symm,c,?_⟩
  · rw [a]
    change some (Report.mk _ (if n≤20 then .yes else if n≤20 then .unknown else .no))=_
    by_cases t : n≤20 <;> simp [t]
  · rw [m]
    change some (Report.mk _ (if n≤0 then .yes else if n≤20 then .unknown else .no))=_
    rw [if_neg (Nat.not_le_of_lt pos)]



theorem lastUnit :
    cash {} early (asked 1) (resources first)=some ⟨⟨80,20,0⟩,.unknown⟩ ∧
    cash {} moved (asked 1) (resources first)=cash {} early (asked 1) (resources first) ∧
    cash {} early (asked 20) (resources first)=some ⟨⟨80,20,0⟩,.unknown⟩ ∧
    ask early 1=some ⟨⟨80,20,0⟩,.yes⟩ ∧ ask early 20=some ⟨⟨80,20,0⟩,.yes⟩ ∧
    ask early 21=some ⟨⟨80,20,0⟩,.no⟩ ∧ ask early 0=none ∧
    ask moved 1=some ⟨⟨80,20,0⟩,.unknown⟩ ∧ ask moved 20=some ⟨⟨80,20,0⟩,.unknown⟩ ∧
    ask moved 21=some ⟨⟨80,20,0⟩,.no⟩ ∧
    ask missing 20=some ⟨⟨20,80,0⟩,.yes⟩ ∧ ask missing 21=some ⟨⟨20,80,0⟩,.unknown⟩ ∧
    ask missing 40=some ⟨⟨20,80,0⟩,.unknown⟩ ∧ ask missing 41=some ⟨⟨20,80,0⟩,.no⟩ := by
  repeat' first | apply And.intro | rfl

theorem oldAndNew (n : Nat) :
    (Means.Course 100 40 80 0 n n ↔ n ≤ 20) ∧
    (Means.Course 40 40 20 0 n n ↔ n=20) := by
  simp only [←Means.path_iff,Means.path,decide_eq_true_eq]
  omega

theorem actualEarlier :
    ask beforeCall 20=some ⟨⟨80,20,0⟩,.yes⟩ ∧ ask beforeCall 21=some ⟨⟨80,20,0⟩,.no⟩ ∧
    ask (ledger (pay first 50 2 60 ⟨2,1⟩ :: ending)) 1=none ∧
    ask (ledger ending 40 40) 40=some ⟨⟨20,80,0⟩,.unknown⟩ ∧
    ask (ledger earlierRows) 40=some ⟨⟨60,40,0⟩,.yes⟩ ∧
    ask (ledger earlierRows) 41=some ⟨⟨60,40,0⟩,.no⟩ ∧
    ask (ledger (earlierRows ++ ending) 39) 19=some ⟨⟨80,20,0⟩,.yes⟩ ∧
    ask (ledger (earlierRows ++ ending) 39) 20=some ⟨⟨80,20,0⟩,.unknown⟩ ∧
    ask (ledger (earlierRows ++ ending) 41) 1=none := by
  repeat' first | apply And.intro | rfl



def foreignEarly := ledger ([pay second 51 2 26 ⟨3,1⟩,pay second 52 2 34 ⟨4,1⟩] ++ ending)



def foreignCorrect := {foreignEarly with letters:=[mainCase.h,history second 21 100 40]}
theorem contracts :
    first.b.key=7 ∧ second.b.key=7 ∧ first.b.deal=17 ∧ second.b.deal=18 ∧
    other early 100=some ⟨⟨0,100,0⟩,.yes⟩ ∧
    ask mixed 28=some ⟨⟨72,28,0⟩,.yes⟩ ∧ ask mixed 29=some ⟨⟨72,28,0⟩,.no⟩ ∧
    other mixed 92=some ⟨⟨8,92,0⟩,.yes⟩ ∧ other mixed 93=some ⟨⟨8,92,0⟩,.no⟩ ∧
    ask foreignEarly 21=some ⟨⟨20,80,0⟩,.unknown⟩ ∧
    cash {} foreignEarly (send second 21 40) (resources second)=some ⟨⟨60,40,0⟩,.yes⟩ ∧
    other foreignEarly 40=none ∧ other foreignEarly 41=none ∧
    other foreignCorrect 40=some ⟨⟨60,40,0⟩,.yes⟩ ∧ other foreignCorrect 41=some ⟨⟨60,40,0⟩,.no⟩ ∧
    ask foreignCorrect 21=ask foreignEarly 21 ∧
    assessCash {} early (send first 21 1) (resources first)=none ∧
    assessCash {} early (send second 11 1) (resources second)=none ∧
    assessCash {} early (asked 1) (resources second)=none := by
  repeat' first | apply And.intro | rfl

def changed (f : Answer → Answer) : Book :=
  {early with letters:=[{mainCase.h with answer:=mainCase.h.answer.map f},history second 21 100 100]}
def redirect (p : Person) := {asked 1 with what:={(asked 1).what with sender:=p}}
def crossing := ledger [pay first 51 2 26 ⟨3,1⟩,pay first 52 2 34 ⟨4,2⟩]
def paidOff := {early with tape:=early.tape ++ [pay first 55 2 21 ⟨6,3⟩]}

theorem attacks :
    ask (changed fun r => {r with deal:=18}) 1=none ∧
    ask (changed fun r => {r with what:={r.what with toId:=21}}) 1=none ∧
    ask (changed fun r => {r with what:={r.what with recipient:=3}}) 1=none ∧
    assessCash {} early (redirect 3) (resources first)=none ∧
    ask {early with full:=.unknown} 1=none ∧
    ask {early with debts:=[first,first,second]} 1=none ∧
    ask {early with members:=[3,5]} 1=none ∧
    ask {early with grounds:=[cover second 4]} 1=none ∧
    ask {early with tape:=early.tape ++ [pay second 54 2 1 ⟨6,3⟩]} 1=none ∧
    ask {mixed with marks:=[mark (pay first 54 2 8 ⟨6,2⟩)]} 1=none ∧
    ask crossing 1=none ∧ ask paidOff 1=some ⟨⟨100,0,1⟩,.no⟩ := by
  repeat' first | apply And.intro | rfl

def byMember := pay first 54 4 8 ⟨6,2⟩
def memberBook : Book :=
  {early with
    tape:=earlierRows ++ [pay first 53 2 12 ⟨5,1⟩,byMember],marks:=[mark byMember],
    grounds:=[cover first 3,cover first 4 20,cover second 4]}
def direct (n : Nat) (v : Evidence) : Sources :=
  let a := resources first cut n
  {a with bank:={a.bank with order:={a.bank.order with permit:=v}}}
def reverse : Book :=
  {early with
    debts:=[first,PartnerDeal.Tests.counter],grounds:=[cover first 4],letters:=[mainCase.h]}

theorem protections :
    ask memberBook 12=some ⟨⟨80,20,0⟩,.yes⟩ ∧ ask memberBook 13=some ⟨⟨80,20,0⟩,.no⟩ ∧
    assessCash {} memberBook (send first 11 20 3) (resources first)=some ⟨⟨80,20,0⟩,.yes⟩ ∧
    ask {memberBook with marks:=[]} 1=none ∧
    assessCash {} early (asked 1) (direct 20 .yes)=some ⟨⟨80,20,0⟩,.no⟩ ∧
    assessCash {} early (asked 1) (direct 20 .unknown)=some ⟨⟨80,20,0⟩,.unknown⟩ ∧
    assessCash {} early (asked 1) (direct 20 .conflict)=some ⟨⟨80,20,0⟩,.conflict⟩ ∧
    assessCash {} early (asked 1) (direct 19 .yes)=some ⟨⟨80,20,0⟩,.yes⟩ ∧
    assessCash {} early (asked 2) (direct 19 .yes)=some ⟨⟨80,20,0⟩,.no⟩ ∧
    ask reverse 1=none ∧
    assessCash {} reverse (asked 1) {(resources first) with other:=some (18,7)}=
      some ⟨⟨80,20,0⟩,.no⟩ := by
  repeat' first | apply And.intro | rfl

def noReply : Book := {early with letters:=[{mainCase.h with answer:=none}]}
def asOf (b : Book) (t : Moment) := assessCash {} b (send first 11 1 4 t) (resources first t)
def answerAtTime (t : Moment) := changed fun a => {a with what:={a.what with refused:=0,received:=some t}}

theorem deadline :
    asOf noReply (atDay 5)=some ⟨⟨60,40,0⟩,.no⟩ ∧
    asOf noReply ⟨5,2⟩=some ⟨⟨72,28,0⟩,.yes⟩ ∧
    ask (answerAtTime (atDay 5)) 1=some ⟨⟨80,20,0⟩,.no⟩ ∧
    ask (answerAtTime ⟨5,2⟩) 1=some ⟨⟨80,20,0⟩,.yes⟩ ∧
    asOf early ⟨3,2⟩=some ⟨⟨26,74,0⟩,.no⟩ ∧
    asOf early ⟨4,2⟩=none ∧ asOf early ⟨4,3⟩=some ⟨⟨60,40,0⟩,.yes⟩ ∧
    ask {noReply with full:=.unknown} 1=none := by
  repeat' first | apply And.intro | rfl

def projected := lettersOf early (asked 1) mainCase (resources first) Test.noOther
theorem sameLetters :
    Correspondence.Well .primary projected ∧
    AnswerTurn.preliminaryAt .keep projected=some 40 ∧
    AnswerTurn.preliminaryAt .replace projected=some 40 ∧
    Presentation.Prefix.reviewAt {} projected.file (asked 1) .yes=some (.assessed .unknown) ∧
    ask early 1=some ⟨⟨80,20,0⟩,.yes⟩ := by
  exact ⟨(Correspondence.fit ..).mp rfl,rfl,rfl,rfl,rfl⟩




def stranger := {request with what:={request.what with body:={request.what.body with byWhom:=5}}}
theorem separateRoles :
    Plural.Active.ceiling Plural.Active.campers 10 20=some 1 ∧
    Plural.Active.ceiling Plural.Active.campers 10 21=some 1 ∧
    transfer painting sale request=some true ∧ transfer painting sale stranger=none ∧
    transfer painting {sale with members:=[]} request=none ∧
    transfer painting {sale with grounds:=[]} request=none ∧
    transfer painting (handed hand) request=some false ∧
    transfer painting {sale with tape:=[hand]} request=none ∧
    transfer painting (handed {hand with what:={hand.what with recipient:=5}}) request=none ∧
    transfer painting sale (fromCash (asked 1))=none ∧ ask sale 1=none := by
  repeat' first | apply And.intro | rfl



def story : AnswerTurn.Story :=
  {facts:=projected.file.facts,relation:=projected.file.relation,
   request:=projected.file.history.request,mail:=projected.file.history.answer.toList,
   entries:=projected.file.entries}
def snapshot : AnswerTurn.Cut :=
  let bank := projected.file.bank
  let files : List Several.Filing :=
    List.zipWith (fun t e => ⟨t,e,none⟩) ["26","34","12","8"] story.entries
  let inv : Several.Inventory :=
    {relation:=story.relation,principal:=story.facts.principal,born:=story.facts.birth,
     history:=projected.file.history,demand:=asked 1,filings:=files,
     pools:=[⟨"cross",100,[⟨"counter",.net story.facts⟩]⟩,⟨"deposit",100,[⟨"account",.bank bank⟩]⟩],
     exhaustive:=.yes,identified:=.yes,compatible:=.yes}
  ⟨asked 1,bank,[],inv,some ⟨story.request,cut,story.mail⟩⟩

theorem turnComparison :
    AnswerTurn.series story snapshot=projected ∧
    (AnswerTurn.evaluate .keep .uncovered story snapshot).map
      (fun r => [r.gate,r.cash,r.left,r.available,r.unpaidPart.lo,r.unpaidPart.hi]) =
      some [40,80,20,0,0,20] ∧
    AnswerTurn.ask .replace .uncovered story snapshot=some .unknown ∧
    AnswerTurn.ask .keep .uncovered story {snapshot with witness:=none}=none ∧
    ask early 1=some ⟨⟨80,20,0⟩,.yes⟩ := by
  repeat' first | apply And.intro | rfl

def attempted : Instruction := ⟨66,17,2,1,7,1,cut,20,true,0⟩
theorem document :
    emptyAttempt first.b (resources first).bank cut 20 attempted=true ∧
    emptyAttempt first.b (resources first).bank cut 20 {attempted with deal:=18}=false ∧
    emptyAttempt first.b (resources first).bank cut 20 {attempted with accepted:=false}=false ∧
    (assessCash {} early (asked 20) (resources first)=some ⟨account early first cut,.yes⟩ ↔
      20 + paid early first cut ≤ 100 ∧ 20 + own early (fromCash (asked 20)) mainCase ≤ 100) := by
  have h : Ready early (asked 20) (resources first) mainCase none :=
    (resized witnesses.1 20 (by decide)).1
  have k := RefusedRemainder.failedDebit (i:=attempted) h rfl rfl {}
  exact ⟨rfl,rfl,rfl,k.2.2.2.2.2⟩

end Dogma.RefusedRemainder.Tests
