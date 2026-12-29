import Dogma.WritRequests
import Dogma.SecondaryOppositionTests

set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
namespace Dogma.Secondary.Correspondence.Settlement.Writ.Requests.Tests
open Triangle
open Triangle.Tests (full claim paidMain sure)
open Notice.Tests (warn joinAt notified without prompt writ)
open Opposition.Tests (old)
open Means.Instant.Test (item noOther)



def forty : Payment :=
  let f := full.x.file
  let r : Answer := ⟨103,17,⟨4,3⟩,⟨3,2,1,0,some ⟨6,6⟩⟩⟩
  {full with actual:=Triangle.Tests.money 40,x:={full.x with
    file:={f with history:={f.history with answer:=some r}}}}

def at11 (u : Nat) : Moment := ⟨11,u⟩
def joined (u : Nat) : Warning.DeliveryRecord := ⟨53,17,at11 u,⟨3,2,8⟩⟩
def docs : Notice.File := {notified with suit:=some (sameDocument forty.x),joins:=[joined 2]}
def file (h : Warning.Horizon) : File := ⟨.primary,.receipt,.suit,h,.maximum,forty,[],docs,old,.yes⟩
def live := file .review
def frozen := file .paid

def bill (p : Payment) (amount uid pos : Nat) : Bill := ⟨uid,17,at11 pos,title p amount⟩
def first := bill forty 40 81 1
def second := bill forty 40 83 3
def both := [asking first,asking second]

def original (s : File) (xs : List Step) (q : Bill) :=
  oppose s.start s.clock s.mode s.horizon s.p s.es s.notices xs q s.complete s.objection

theorem previousEntry :
    original live [] first=some (40,.yes) ∧
    original live [asking first] second=some (40,.yes) ∧
    original {live with p:={forty with cut:=at11 2}} [asking first] second=none ∧
    original {live with p:={forty with cut:=at11 2}} [] second=some (40,.no) ∧
    original {live with p:={forty with cut:=at11 3}} [asking first] (bill forty 40 84 8)=none := by
  repeat' first | apply And.intro | rfl

def firstRow : Row := ⟨asking first,40,40,false,some .yes⟩
def secondRow : Row := ⟨asking second,40,40,true,some .no⟩
def page (rs : List Row) (b : Bool) : Option State := some ⟨title forty 40,⟨rs,40⟩,b⟩

theorem threeMoments :
    evaluate live both (at11 0)=page [] false ∧
    evaluate live both (at11 1)=page [firstRow] false ∧
    evaluate live both (at11 2)=page [firstRow] true ∧
    evaluate live both (at11 3)=page [firstRow,secondRow] true ∧
    evaluate frozen both (at11 3)=page [firstRow,{secondRow with met:=false,mayObject:=some .yes}] false ∧
    reply live [] first=some (40,.yes) ∧ reply live [asking first] second=some (40,.no) ∧
    reply frozen [asking first] second=some (40,.yes) ∧
    reply {live with p:={forty with cut:=at11 3}} [asking first] second=some (40,.no) ∧
    reply {live with clock:=.dispatch} [] first=none := by
  repeat' first | apply And.intro | rfl

def notice : Order := ⟨.warn,3,2,17,7,8,⟨6,5⟩,.paid⟩
def lawsuit (h : Warning.Horizon) : Order := ⟨.join,3,2,17,7,8,⟨6,5⟩,h⟩
def separately : Order := ⟨.join,3,2,17,7,51,⟨8,0⟩,.review⟩

theorem prescriptions :
    issue .suit .review forty.x docs ⟨6,4⟩ .warn=none ∧
    issue .suit .review forty.x without ⟨6,5⟩ .warn=some notice ∧
    issue .suit .review forty.x without ⟨6,5⟩ .join=some (lawsuit .review) ∧
    issue .suit .review forty.x docs (at11 3) .join=some (lawsuit .review) ∧
    issue .suit .review forty.x docs (at11 3) .warn=some notice ∧
    issue .ordinary .review forty.x without (at11 3) .join=none ∧
    issue .ordinary .review forty.x prompt ⟨7,9⟩ .warn=some notice ∧
    issue .ordinary .review forty.x prompt ⟨7,9⟩ .join=none ∧
    issue .ordinary .review forty.x prompt ⟨8,0⟩ .join=some separately ∧
    issue .ordinary .review forty.x {prompt with suit:=some {writ with uid:=8}} ⟨8,0⟩ .join=none ∧
    issue .ordinary .review forty.x {prompt with suit:=some {writ with deal:=18}} ⟨8,0⟩ .join=none ∧
    issue .suit .paid forty.x {without with complete:=.unknown} ⟨8,0⟩ .join=some (lawsuit .paid) ∧
    inspect .suit .paid forty.x {without with complete:=.unknown} none ⟨8,0⟩ .join=none ∧
    inspect .ordinary .review forty.x prompt none ⟨8,0⟩ .join=some ⟨separately,true,.absent⟩ ∧
    inspect .ordinary .review forty.x prompt none ⟨9,3⟩ .join=some ⟨separately,true,.timely⟩ := by
  repeat' first | apply And.intro | rfl

def delayedLetter := {docs with letters:=[warn 6]}
def lateSuit := {live with mode:=.ordinary,notices:=Notice.Attendance.Tests.late}
def doubtful := {live with p:=Notice.Attendance.Tests.uncertain,mode:=.ordinary,notices:=prompt}

theorem separateActs :
    audit live ⟨9,3⟩ .warn=some ⟨notice,true,.absent⟩ ∧
    audit live ⟨9,4⟩ .warn=some ⟨notice,true,.timely⟩ ∧
    audit live (at11 1) .join=some ⟨lawsuit .review,true,.absent⟩ ∧
    audit live (at11 2) .join=some ⟨lawsuit .review,true,.timely⟩ ∧
    audit frozen (at11 1) .join=some ⟨lawsuit .paid,true,.absent⟩ ∧
    audit frozen (at11 2) .join=some ⟨lawsuit .paid,true,.late⟩ ∧
    audit {live with notices:=delayedLetter} ⟨9,5⟩ .warn=some ⟨notice,true,.absent⟩ ∧
    audit {live with notices:=delayedLetter} ⟨9,6⟩ .warn=some ⟨notice,true,.late⟩ ∧
    audit {live with notices:={docs with letters:=[warn 5]}} ⟨9,5⟩ .warn=none ∧
    reply {live with notices:=delayedLetter} [asking first] second=some (40,.yes) ∧
    reply {frozen with notices:=delayedLetter} [asking first] second=some (40,.yes) ∧
    checkAt lateSuit ⟨9,5⟩=some true ∧ checkAt lateSuit ⟨9,6⟩=some false ∧
    checkAt {lateSuit with horizon:=.paid} ⟨9,6⟩=some true ∧
    audit {lateSuit with horizon:=.paid} ⟨9,6⟩ .join=
      some ⟨{separately with test:=.paid,since:=⟨9,6⟩},false,.absent⟩ ∧
    audit doubtful ⟨9,5⟩ .warn=some ⟨notice,true,.timely⟩ ∧
    audit doubtful ⟨9,5⟩ .join=some ⟨separately,true,.timely⟩ ∧
    evaluate doubtful [] ⟨9,5⟩=none := by
  repeat' first | apply And.intro | rfl





def part : Payment :=
  {full with x:=claim (item 0 noOther) 60,before:=[paidMain 40],actual:=Triangle.Tests.money 60}
def series (m : Share) : File := ⟨.primary,.receipt,.ordinary,.paid,m,part,[],without,old,.yes⟩
def low := series (.overlap 40)
def high := series .maximum
def ask20 := bill part 20 81 1
def askNext (n : Nat) := bill part n 83 3
def transfer (p : Payment) (t : Title) (cash id pos : Nat) : Step :=
  ⟨id,p.x.file.relation.debt.deal,at11 pos,.pay t
    ⟨p.actual.uid,2,3,.money 1,cash⟩⟩
def paid10 (n : Nat) := transfer part (title part n) 10 82 2
def start20 (n : Nat) := [asking ask20,paid10 n]
def choose (n : Nat) := PartCall.chosen .paid part without ⟨ask20,.yes⟩ old n

theorem oldAndNew :
    PartCall.range part=some ⟨20,60⟩ ∧
    choose 20=some (title part 20,.yes) ∧ choose 60=some (title part 60,.yes) ∧
    reply low [] ask20=some (20,.yes) ∧ reply high [] ask20=some (60,.yes) ∧
    original high (start20 20) (askNext 10)=none ∧
    original high (start20 60) (askNext 10)=some (50,.yes) ∧
    reply low (start20 20) (askNext 10)=some (10,.yes) ∧
    reply low (start20 20) (askNext 11)=none ∧
    reply low (start20 20) (askNext 20)=none ∧
    reply high (start20 60) (askNext 10)=some (50,.yes) ∧
    reply high (start20 60) (askNext 50)=some (50,.yes) ∧
    reply high (start20 60) (askNext 51)=none ∧
    reply (series (.overlap 0)) (start20 60) (askNext 50)=some (50,.yes) ∧
    reply (series (.overlap 17)) (start20 43) (askNext 32)=some (33,.yes) ∧
    reply (series (.overlap 41)) [] ask20=none ∧
    reply low (start20 60) (askNext 10)=none ∧
    reply high (start20 20) (askNext 10)=none := by
  repeat' first | apply And.intro | rfl

def repaidAll := start20 20 ++ [asking (askNext 10), transfer part (title part 20) 10 84 4]
def left (s : File) (xs : List Step) (i : Nat) :=
  (evaluate s xs (at11 i)).map (fun z => (z.basis.amount,z.account.left))

theorem amounts :
    left low repaidAll 0=some (20,20) ∧ left low repaidAll 1=some (20,20) ∧
    left low repaidAll 2=some (20,10) ∧ left low repaidAll 3=some (20,10) ∧
    left low repaidAll 4=some (20,0) ∧
    reply low repaidAll (bill part 1 85 5)=none ∧
    reply low (start20 20) (askNext 0)=none ∧
    reply low (start20 20 ++ [asking (askNext 11)]) (bill part 1 85 5)=none ∧
    reply low (start20 20 ++ [asking (askNext 10)]) (bill part 10 85 5)=some (10,.yes) ∧
    left low [transfer part (title part 20) 21 82 2] 2=none ∧
    left low [transfer part (title part 20) 0 82 2] 2=none ∧
    left low [paid10 20,paid10 20] 2=none ∧
    left low [paid10 20,asking ask20] 2=none ∧
    left low [paid10 20,asking (askNext 11)] 2=some (20,10) ∧
    left low [paid10 20,asking (askNext 11)] 3=none ∧
    left low [paid10 20,transfer part (title part 20) 11 84 4] 4=none := by
  repeat' first | apply And.intro | rfl

def swapped (t : Title) := reply low [asking ask20,transfer part t 10 82 2] (askNext 10)
def wrongCash (d : Delivery) :=
  reply low [asking ask20,⟨82,17,at11 2,.pay (title part 20) d⟩] (askNext 10)
def other (b : Opposition.Objection) := reply {low with objection:=b} (start20 20) (askNext 10)

theorem identityAttacks :
    swapped {title part 20 with paid:=43}=none ∧
    swapped {title part 20 with start:=⟨9,6⟩}=none ∧
    swapped {title part 20 with creditor:=4}=none ∧
    swapped {title part 20 with debtor:=1}=none ∧
    swapped {title part 20 with debt:=8}=none ∧
    swapped {title part 20 with deal:=18}=none ∧
    wrongCash ⟨7,2,3,.money 1,10⟩=none ∧ wrongCash ⟨42,2,1,.money 1,10⟩=none ∧
    wrongCash ⟨42,4,3,.money 1,10⟩=none ∧ wrongCash ⟨42,2,3,.money 2,10⟩=none ∧
    reply low (start20 20) {askNext 10 with what:={title part 10 with paid:=7}}=none ∧
    other {old with previous:=9}=none ∧ other {old with holder:=4}=none ∧
    other {old with opponent:=3}=none ∧ other {old with debt:=6}=none ∧
    other {old with heldThen:=.unknown}=some (10,.unknown) ∧
    other {old with heldThen:=.conflict}=some (10,.conflict) ∧
    other {old with heldThen:=.no}=some (10,.no) ∧
    reply {high with p:=sure} [] ask20=none ∧
    reply {low with complete:=.unknown} [] ask20=none ∧
    reply {low with notices:={without with complete:=.unknown}} [] ask20=none := by
  repeat' first | apply And.intro | rfl



def collision (uid : Nat) : File :=
  {high with p:=full,notices:={without with suit:=some {writ with uid:=uid,time:=⟨10,2⟩}}}
def changedJoin (j : Warning.DeliveryRecord) :=
  {live with notices:={docs with joins:=[j]}}
def q84 := bill full 40 84 8

theorem timingAttacks :
    original (collision 84) [] q84=some (100,.yes) ∧
    reply (collision 84) [] q84=none ∧ reply (collision 85) [] q84=some (100,.yes) ∧
    reply (changedJoin {joined 2 with uid:=81}) [] first=some (40,.yes) ∧
    reply (changedJoin {joined 2 with uid:=81}) [asking first] second=none ∧
    reply (changedJoin {joined 2 with uid:=83}) [asking first] second=none ∧
    reply (changedJoin (joined 1)) [] first=none ∧
    reply (changedJoin (joined 3)) [asking first] second=none ∧
    reply (changedJoin (joined 4)) [asking first] second=some (40,.yes) ∧
    reply (changedJoin {joined 2 with what:=⟨3,2,51⟩}) [asking first] second=some (40,.yes) ∧
    reply (changedJoin {joined 2 with what:=⟨3,4,8⟩}) [asking first] second=some (40,.yes) ∧
    reply live [asking first] {second with uid:=81}=none ∧
    reply live [] {first with uid:=103}=none ∧
    reply live [] {first with time:=forty.actual.time}=none ∧
    reply live [] {first with time:=⟨9,4⟩}=none ∧
    reply live [] {first with time:=⟨9,6⟩}=some (40,.yes) ∧
    reply live [asking first] {second with time:=first.time}=none ∧
    reply live [asking first] {second with deal:=18}=none ∧
    reply {live with mode:=.ordinary} [] first=none ∧
    reply live [asking first] {second with uid:=53}=none := by
  repeat' first | apply And.intro | rfl



theorem compatible :
    reply live [] first=original live [] first ∧
    (∀ k e,reply low [] ask20=some (k,e) ↔
      k=20 ∧ choose 20=some (title part 20,e)) := by
  refine ⟨agreement (s:=live) (q:=first) ⟨rfl,rfl,rfl,rfl⟩ rfl,?_⟩
  obtain ⟨_,_,r,a,n,g,pos,eq⟩ := (originates ..).mp
    (show origin low.share low.start low.clock low.p low.es=some (title part 20) from rfl)
  have size : n=20 := congrArg Title.amount eq.symm
  subst n
  have earlier : Reviewed low.p.x r :=
    (hearing ..).mp ((show hearClaim low.p.x=admitted low.start low.clock low.p low.es from rfl).trans
      ((branch ..).mpr a))
  exact partialAgreement (s:=low) (q:=ask20) ⟨rfl,rfl,rfl,rfl⟩ rfl earlier a
    ((Triangle.paid ..).mp rfl) rfl rfl g pos ((Notice.linked ..).mp rfl) rfl (by decide)

theorem changedFacts : ¬ Stable live second.time := by
  intro s
  have bad := congrArg Notice.File.joins s.acts
  change [joined 2]=[] at bad
  contradiction


def united : File :=
  {low with mode:=.suit,horizon:=.review,notices:={docs with suit:=some (sameDocument part.x)}}
def sequence := [asking ask20,asking (askNext 20),transfer part (title part 20) 10 84 4]
def afterTen := bill part 10 85 5

theorem together :
    reply united [] ask20=some (20,.yes) ∧
    reply united [asking ask20] (askNext 20)=some (20,.no) ∧
    reply united sequence afterTen=some (10,.no) ∧
    reply {united with horizon:=.paid} sequence afterTen=some (10,.yes) ∧
    reply united sequence (bill part 11 85 5)=none ∧
    (evaluate united (sequence++[asking afterTen]) (at11 5)).map
      (fun z => z.account.rows.map (fun r => (r.event.time,r.before,r.after,r.mayObject)))=
      some [(at11 1,20,20,some .yes),(at11 3,20,20,some .no),
        (at11 4,20,10,none),(at11 5,10,10,some .no)] := by
  repeat' first | apply And.intro | rfl

def addMail (i : Nat) (t : Moment) : File :=
  {low with es:=[⟨i,17,t,⟨3,2,1,0,none⟩⟩]}

theorem laterMail :
    reply (addMail 81 (at11 2)) [] ask20=some (20,.yes) ∧
    reply (addMail 81 (at11 2)) [asking ask20] (askNext 10)=none ∧
    reply (addMail 89 (at11 2)) [asking ask20] (askNext 10)=some (20,.yes) ∧
    reply (addMail 89 (at11 3)) [asking ask20] (askNext 10)=none ∧
    reply (addMail 89 (at11 4)) [asking ask20] (askNext 10)=some (20,.yes) := by
  repeat' first | apply And.intro | rfl

end Dogma.Secondary.Correspondence.Settlement.Writ.Requests.Tests
