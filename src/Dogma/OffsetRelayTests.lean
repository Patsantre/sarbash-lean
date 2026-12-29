import Dogma.OffsetRelayBook

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
namespace Dogma.Offset.Relay.Tests
open Cession

def day (d : Nat) : Moment := ⟨d,0⟩
def debt : Right :=
  ⟨⟨7,17,21,.agreement,10,20,.doAct,.money 1,100⟩,.ordinary,⟨day 5,none,none⟩⟩
def ab : Leg :=
  {move:=⟨31,17,7,10,20,30,day 6⟩,sale:=⟨20,30,true,true,80⟩,known:=some (day 6)}
def bc : Leg :=
  {move:=⟨32,17,7,10,30,40,day 12⟩,sale:=⟨30,40,true,true,50⟩,known:=some (day 12)}
def chain : Chain := ⟨debt,ab,bc,day 25⟩

def letter (m : Move) (d : Nat) : Mail.Letter :=
  ⟨m,m.old,m.debtor,m.next,true,true,m.date,some (day d)⟩
def mailbox (xs : List Mail.Letter) : Cut.Mailbox := ⟨⟨.writing,xs,[]⟩,true,true⟩
def box (x y : Nat) := mailbox [letter bc.move y,letter ab.move x]

def x : Source :=
  ⟨{b:=⟨7,18,22,.agreement,20,10,.doAct,.money 1,40⟩,term:=.demand},day 10,day 11⟩
def y : Source :=
  ⟨{b:=⟨7,19,23,.agreement,30,10,.doAct,.money 1,25⟩,term:=.on (day 15)},day 13,day 14⟩
def facts : Facts :=
  {chain,mail:=box 10 16,labels:=⟨(17,7),(27,8)⟩,sources:=⟨x,y⟩,
    aliases:=some ⟨(28,8),(29,8)⟩}


def b : Act :=
  ⟨.one,.one,⟨⟨61,17,day 19,⟨10,30,7,7,30,some (day 20)⟩⟩,some 18⟩,day 20⟩
def c : Act :=
  ⟨.two,.one,⟨⟨62,27,day 21,⟨10,40,8,8,30,some (day 22)⟩⟩,some 28⟩,day 22⟩
def other : Act := {c with source:=.two,doc:={c.doc with other:=some 29}}
def docs : Request := ⟨facts,[b,c]⟩

def fixed : Policy := ⟨.first,.first,.first,none⟩
def later : Policy := ⟨.first,.acquisition,.acquisition,none⟩
def near : Policy := ⟨.previous,.acquisition,.acquisition,none⟩
def leaving : Policy := ⟨.either,.leave,.leave,none⟩

def amounts (w : Law) (f : Facts) (xs : List Act) :=
  (evaluate w f xs).map (fun r => r.book.amounts)

def report (w : Law) (f : Facts) (xs : List Act) :=
  (evaluate w f xs).map fun r =>
    (r.book.amounts,remaining r,r.rights.1.prior.b.units,
      room r.rights r.book.used .one,room r.rights r.book.used .two,
      balance f r.book.used .one,balance f r.book.used .two)

def withX (a : Source) : Facts := {facts with sources:=⟨a,y⟩}
def obligor (v : Person) := withX {x with claim:={x.claim with b:={x.claim.b with debtor:=v}}}
def firstAt (n : Nat) := {facts with mail:=box n 16}

theorem readings :
    receipts facts=some ⟨day 10,day 16⟩ ∧
    report (words fixed) facts [b,c]=some ([30,10],60,20,0,40,0,25) ∧
    report (listed fixed) facts [b,c]=some ([0,0],100,20,30,50,40,25) ∧
    report (listed later) facts [b,c]=some ([0,30],70,20,30,20,10,25) ∧
    report (words fixed) facts []=some ([],100,20,30,50,40,25) ∧
    report (words leaving) facts [b,other]=some ([30,25],45,20,0,25,10,0) ∧
    report (words near) facts [b,c]=some ([30,0],70,20,0,50,10,25) := by
  repeat' first | apply And.intro | rfl

theorem oneDebtor :
    amounts (words later) facts [c]=some [30] ∧
    amounts (words near) facts [c]=some [0] ∧
    amounts (words later) (obligor 30) [c]=some [0] ∧
    amounts (words near) (obligor 30) [c]=some [30] ∧
    amounts (words leaving) (obligor 55) [c]=some [0] ∧
    amounts (words leaving) (obligor 40) [c]=some [0] ∧
    title (obligor 30).chain=title facts.chain ∧
    title {chain with second:={bc with move:={bc.move with debtor:=11}}}=none ∧
    title {chain with second:={bc with move:={bc.move with old:=20}}}=none ∧
    title {chain with second:={bc with move:={bc.move with deal:=27}}}=none ∧
    title {chain with second:={bc with sale:={bc.sale with quantity:=81}}}=none := by
  repeat' first | apply And.intro | rfl

theorem oneDate :
    amounts (listed fixed) (firstAt 10) [b,c]=some [0,0] ∧
    amounts (listed fixed) (firstAt 11) [b,c]=some [30,10] ∧
    amounts (words fixed) (firstAt 11) [b,c]=some [30,10] ∧
    amounts (words fixed) (firstAt 9) [b,c]=some [0,0] ∧
    amounts (words {fixed with birth:=some .first}) facts [c]=some [0] ∧
    amounts (words {fixed with birth:=some .acquisition}) facts [c]=some [30] ∧
    amounts (words fixed) (withX {x with arisen:=day 23}) [c]=some [0] := by
  repeat' first | apply And.intro | rfl

def dueAt (n : Nat) :=
  withX {x with basis:=day 7,arisen:=day 8,claim:={x.claim with term:=.on (day n)}}
def between := withX {x with basis:=day 12,arisen:=day 13,claim:={x.claim with term:=.missing}}

theorem twoClocks :
    amounts (words fixed) (dueAt 9) [c]=some [30] ∧
    amounts (words fixed) (dueAt 10) [c]=some [0] ∧
    amounts (listed fixed) (dueAt 10) [c]=some [0] ∧
    amounts (words {fixed with ground:=.acquisition}) (dueAt 10) [c]=some [0] ∧
    amounts (listed {fixed with term:=.acquisition}) (dueAt 10) [c]=some [30] ∧
    amounts (words later) (dueAt 16) [c]=some [0] ∧
    amounts (words fixed) between [c]=some [0] ∧
    amounts (listed {fixed with ground:=.acquisition}) between [c]=some [30] ∧
    amounts (words {fixed with term:=.acquisition}) between [c]=some [0] := by
  repeat' first | apply And.intro | rfl

def withMail (m : Cut.Mailbox) : Facts := {facts with mail:=m}
def swapped := withMail (box 18 16)
def many := withMail (mailbox [letter ab.move 13,letter bc.move 18,letter ab.move 10,
  letter bc.move 16,{letter ab.move 8 with addressed:=12},letter bc.move 11])
def missing := withMail (mailbox [letter ab.move 10])
def incomplete := withMail {facts.mail with complete:=false}
def conflict := withMail {facts.mail with consistent:=false}

theorem letters :
    receipts many=some ⟨day 10,day 16⟩ ∧
    receipts swapped=some ⟨day 18,day 16⟩ ∧
    amounts (listed fixed) swapped [c]=some [30] ∧
    notices missing=⟨.received (day 10),.absent⟩ ∧
    notices incomplete=⟨.unknown,.unknown⟩ ∧
    notices conflict=⟨.conflict,.conflict⟩ ∧
    evaluate (words fixed) missing [c]=none ∧
    evaluate (words fixed) incomplete [c]=none ∧
    evaluate (words fixed) conflict [c]=none ∧
    (review fixed ⟨missing,[c]⟩).acquired.isSome=true := by
  repeat' first | apply And.intro | rfl

def stale := {c with doc:={c.doc with other:=some 18}}
def noDeal := {c with doc:={c.doc with other:=none}}
def copy := {c with doc:={c.doc with n:={c.doc.n with uid:=61}}}
def changeText (s : Statement) := {c with doc:={c.doc with n:={c.doc.n with what:=s}}}

theorem badPapers :
    named facts noDeal=.error .missing ∧ named facts stale=.error .wrong ∧
    named facts {c with source:=.two}=.error .wrong ∧
    evaluate (words fixed) facts [stale]=none ∧
    evaluate (words fixed) facts [noDeal]=none ∧
    evaluate (words fixed) facts [b,copy]=none ∧
    evaluate (words fixed) facts [c,b]=none ∧
    amounts (words fixed) facts [changeText {c.doc.n.what with received:=none}]=some [0] ∧
    amounts (words fixed) facts [changeText {c.doc.n.what with toParty:=30}]=some [0] ∧
    amounts (words fixed) facts [changeText {c.doc.n.what with fromParty:=11}]=some [0] ∧
    amounts (words fixed) {facts with stops:=[.statute]} [c]=some [0] ∧
    amounts (words fixed) (withX {x with claim:={x.claim with bars:=[.agreement]}}) [c]=some [0] ∧
    amounts (words fixed) (withX {x with claim:={x.claim with b:={x.claim.b with object:=.money 2}}})
      [c]=some [0] ∧
    evaluate (words fixed) (withX {x with basis:=day 12}) [c]=none := by
  repeat' first | apply And.intro | rfl

def size (n : Nat) := withX {x with claim:={x.claim with b:={x.claim.b with units:=n}}}
def clone := {facts with sources:=⟨x,{x with claim:={x.claim with b:={x.claim.b with deal:=19}}}⟩}
def overlap := {facts with aliases:=some ⟨(28,8),(18,7)⟩}
def lateB := proposal facts .one .one (day 24) 63 30



theorem attacks :
    active facts .one .one=(18,7) ∧ active facts .two .one=(28,8) ∧
    amounts (words fixed) facts [b]=some [30] ∧
    amounts (words fixed) facts [c]=some [30] ∧
    amounts (words fixed) facts [b,c]=some [30,10] ∧
    report (words fixed) facts [c,lateB]=some ([30,10],60,20,20,20,0,25) ∧
    amounts (words fixed) (size 30) [b,c]=some [30,0] ∧
    evaluate (words fixed) clone [b,other]=none ∧
    evaluate (words fixed) overlap [b,c]=none ∧
    evaluate (words fixed) {facts with labels:=⟨(18,7),(27,8)⟩} [b,c]=none := by
  repeat' first | apply And.intro | rfl

def witness : Answer :=
  ⟨(Cession.splitAt debt ab.move 80,
     Cession.splitAt (Cession.splitAt debt ab.move 80).acquired bc.move 50),
     ⟨day 10,day 16⟩,⟨[30,10],⟨⟨30,0⟩,⟨10,0⟩⟩⟩⟩
def intact : Answer := {witness with book:=⟨[0,0],start⟩}

theorem actual :
    Result (words fixed) facts [b,c] witness ∧ Result (listed fixed) facts [b,c] intact :=
  (paired fixed docs witness intact).mp ⟨rfl,rfl⟩

theorem canAct :
    opportunity (words fixed) facts witness.rights witness.dates start .two .one (day 22)=true ∧
    opportunity (listed fixed) facts witness.rights witness.dates start .two .one (day 22)=false ∧
    opportunity (words fixed) facts witness.rights witness.dates witness.book.used .two .one
      (day 23)=false ∧
    (∃ q, 0<debit (words fixed) facts witness.rights witness.dates start ⟨.two,.one,q,day 22⟩) :=
  ⟨rfl,rfl,rfl,(opportunity_iff (words fixed) facts witness.rights witness.dates start .two .one (day 22) rfl).mp rfl⟩



theorem noMix (g : Joined.Plan) (r : Answer) (ok : underPlan g fixed docs=some r) :
    r.book.amounts≠[30,0] := by
  have h := (common fixed docs r).mp ⟨g,ok⟩
  have both := (paired fixed docs witness intact).mpr actual
  rcases h with h|h
  · rw [Option.some.inj (h.symm.trans both.1)]
    decide
  · rw [Option.some.inj (h.symm.trans both.2)]
    decide

theorem giveNoFallback :
    underPlan ⟨.could,.free,true⟩ fixed docs=none ∧
    underPlan ⟨.list,.free,true⟩ fixed docs=some intact ∧
    underPlan ⟨.words,.free,true⟩ fixed docs=some witness := ⟨rfl,rfl,rfl⟩

def laterSameDay := withMail (mailbox
  [{letter ab.move 10 with reached:=some ⟨10,1⟩},letter bc.move 16])
def afterBoth := withX {x with basis:=day 17,arisen:=day 17}
def onSeventeenth := {afterBoth with mail:=swapped.mail}

theorem positions :
    amounts (listed fixed) laterSameDay [c]=some [30] ∧
    amounts (words fixed) afterBoth [c]=some [0] ∧
    amounts (listed fixed) onSeventeenth [c]=some [30] ∧
    amounts (words later) onSeventeenth [c]=some [0] ∧
    amounts (words leaving) onSeventeenth [c]=some [30] ∧
    amounts (words leaving) facts [other]=some [25] ∧
    amounts (words {leaving with term:=.first}) facts [other]=some [0] := by
  repeat' first | apply And.intro | rfl

end Dogma.Offset.Relay.Tests
