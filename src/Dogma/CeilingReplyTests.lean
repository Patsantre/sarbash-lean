import Dogma.CeilingReplyBounds
import Dogma.DelayIndexedTrials

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 18000000
namespace Dogma.Guarantee.Ceiling.Reply.Tests
open Delay.Trial (seal data)
open Review (Dates)




def mark (i : Nat) := {Review.old with slot:=i,dated:=8}
def doc : Delay.Case := {Delay.Indexed.Tests.two with stamps:=[mark 1,mark 0]}
def no (x : Delay.Case) := {x with chosen:={x.chosen with positive:=false}}
def forSum (x : Delay.Case) (n : Nat) := {x with request:={x.request with requested:=n}}
def hundred := forSum doc 100
def denied := no hundred
def overLimit := forSum doc 101
def view (x : Delay.Case) : Input := {x:=x,cut:=Delay.Trial.t}
def days : Dates := ⟨12,16⟩
def terms (x : Delay.Case) (units : Nat) : Terms :=
  let p := Delay.Trial.loss
  ⟨{data with proof:=some {p with origin:=Delay.debt x,loss:={p.loss with units:=units}}},
    .broad,.absence,.yes⟩
def proof151 := terms hundred 151
def readAt (x : Delay.Case) := review (view x)
def due (x : Delay.Case) (d := proof151) := (run (view x) d).consequence
def open73 : Position := ⟨days,73,0,0,73,.delay⟩
def open100 : Position := ⟨days,100,0,0,100,.delay⟩
def price151 : Quote := (150,some 1,some 151)

theorem packet :
    Desk.clean (desk (view doc))=true ∧
    (Desk.rows (desk (view doc))).map (·.slot)=[0,1] ∧
    readAt doc=some (days,.pay 73) ∧ readAt (no doc)=some (days,.pay 73) ∧
    answer (view (no doc))=some (⟨16,1⟩,false) ∧
    position (view (no doc))=some open73 ∧
    readAt {doc with stamps:=[mark 0]}=some (days,.pending) ∧
    readAt {doc with stamps:=[mark 0,mark 0]}=some (days,.pending) ∧
    readAt {doc with stamps:=[mark 0,mark 1,{mark 0 with exhibit:=88}]}=some (days,.pending) ∧
    readAt {doc with stamps:=[mark 0,{mark 1 with form:=false}]}=some (days,.refuse) ∧
    readAt {doc with request:=Call.attach Call.act}=some (days,.refuse) ∧
    readAt overLimit=some (days,.refuse) ∧ answer (view overLimit)=some (⟨16,1⟩,true) ∧
    due overLimit=none ∧ due (no overLimit)=none := by
  repeat' first | apply And.intro | rfl

def lastSheet (n : Nat) := {doc.request.main with
  annexes:=[Call.act],sent:=⟨10,2⟩,delivery:=.received ⟨n,2⟩,accompaniesRequest:=some true}
def together := seal {doc with d:={doc.d with filing:={doc.d.filing with supplements:=.linked}}}
def splitAt (n : Nat) := {together with request:={doc.request with
    main:={doc.request.main with annexes:=[Call.act]},additions:=[lastSheet n]}}
def separate := splitAt 11
def blocked := seal {separate with d:={doc.d with filing:={doc.d.filing with supplements:=.together}}}

theorem packaging :
    Delay.Indexed.objective together Delay.Trial.t .different=some (days,73,0) ∧
    Delay.Indexed.objective separate Delay.Trial.t .different=none ∧
    (Desk.rows (desk (view separate))).map (·.slot)=[0,1] ∧
    readAt together=some (days,.pay 73) ∧ readAt separate=readAt together ∧
    position (view separate)=some open73 ∧
    readAt blocked=some (days,.refuse) ∧
    readAt (splitAt 12)=some (⟨13,17⟩,.pay 73) ∧
    readAt (splitAt 14)=some (⟨15,19⟩,.pay 73) ∧
    position (view (splitAt 14))=some ⟨⟨15,19⟩,73,0,0,73,.openPeriod⟩ ∧
    answer (view {separate with chosen:={doc.chosen with made:=⟨11,2⟩}})=none ∧
    answer (view {separate with chosen:={doc.chosen with made:=⟨11,3⟩}})=some (⟨11,3⟩,true) := by
  repeat' first | apply And.intro | rfl

theorem negative :
    Delay.Indexed.figure denied Delay.Trial.t .different proof151.data .broad .absence=none ∧
    run (view denied) proof151=
      ⟨some (days,.pay 100),some (⟨16,1⟩,false),true,some 0,some (open100,some price151)⟩ ∧
    due hundred=some (open100,some price151) ∧
    due (no (forSum separate 100))=some (open100,some price151) ∧
    due denied (terms hundred 149)=some (open100,some (150,some 0,some 150)) ∧
    due denied (terms hundred 150)=some (open100,some (150,some 0,some 150)) ∧
    due denied (terms hundred 152)=some (open100,some (150,some 2,some 152)) := by
  repeat' first | apply And.intro | rfl



def small : Terms :=
  let d := terms doc 151
  let rates : Overdue.PublicationFile.Papers :=
    {Delay.Trial.papers with rates:=⟨Delay.Trial.place,[⟨7,true,.retailDeposit,1,17,19,17,2500000⟩],none⟩}
  {d with data:={d.data with rates:=rates}}
def extended (x : Delay.Case) := seal {x with days:=some 8}
def eighth : Dates := ⟨12,19⟩
def note : Desk.Refusal := ⟨5,8,3,1,⟨16,1⟩,.request⟩
def reason : Desk.Message := ⟨⟨5,8,3,1,true,none,⟨16,2⟩,false⟩,.request⟩

theorem difference :
    Desk.event (desk (view (no doc))) note=true ∧
    Desk.supported (desk (view (no doc))) note=false ∧
    Desk.performed (desk (view (no doc))) note []=false ∧
    Desk.performed (desk (view (no doc))) note [reason]=true ∧
    Desk.supported (desk (view (no overLimit))) note=true ∧
    due (no doc) small=some (open73,some price151) ∧
    due (no separate) small=some (open73,some price151) ∧
    due (no overLimit) small=none ∧
    due {doc with chosen:={doc.chosen with bank:=77}} small=some (open73,some price151) ∧
    answer (view {doc with chosen:={doc.chosen with bank:=77}})=none ∧
    due (extended (no doc)) small=some (⟨eighth,73,0,0,73,.openPeriod⟩,none) ∧
    (run {view (no doc) with clock:=.reviewOnly} small).consequence=
      some ({open73 with stage:=.noDate},none) ∧
    (run {view (no doc) with cut:=⟨16,9⟩} small).consequence=
      some ({open73 with stage:=.openPeriod},none) := by
  repeat' first | apply And.intro | rfl

def half := Ledger.money 401 16 2 8 72
def lastOne := Ledger.money 402 18 1 8 1
def pair := {(no doc) with paid:=[half,lastOne]}
def full := {pair with paid:=[half,{lastOne with time:=⟨16,3⟩}]}
def beforeDecision := {pair with paid:=[Ledger.money 405 15 1 8 73]}
def six := {pair with paid:=[Ledger.money 403 17 2 8 73]}
theorem realMoney :
    due pair=some (⟨days,73,72,73,0,.delay⟩,some (1,none,some 1)) ∧
    due full=some (⟨days,73,73,73,0,.paidInTime⟩,some (0,none,some 0)) ∧
    (run (view beforeDecision) small).inSequence=false ∧
    due beforeDecision small=due full ∧
    position (view six)=some ⟨days,73,0,73,0,.delay⟩ ∧
    position (view (extended six))=some ⟨eighth,73,73,73,0,.paidInTime⟩ ∧
    (run (view {pair with paid:=[half,{lastOne with what:={lastOne.what with received:=false}}]})
      small).actual=some 72 ∧
    position (view {pair with paid:=[{half with what:={half.what with beneficiary:=7}},lastOne]})=
      some ⟨days,73,0,1,72,.delay⟩ ∧
    position (view {pair with paid:=[half,{lastOne with uid:=401}]})=none ∧
    position (view {pair with paid:=[lastOne,half]})=none ∧
    position (view {pair with paid:=[Ledger.money 405 17 1 8 74]})=none ∧
    position (view {pair with paid:=[Ledger.money 405 17 1 9 73]})=none ∧
    position (view {separate with paid:=[Ledger.money 405 11 2 8 73]})=none := by
  repeat' first | apply And.intro | rfl

def endOn (x : Delay.Case) (last : Nat) :=
  seal {x with d:={x.d with text:={x.d.text with last:=last}}}
def edge := endOn (no separate) 19
def expired := endOn (no separate) 18

theorem ends :
    due edge small=some (open73,some price151) ∧
    due expired small=some ({open73 with stage:=.expired},none) ∧
    (run {view expired with ends:=.submitted} small).consequence=some (open73,some price151) ∧
    (run {view expired with cut:=⟨18,9⟩} small).consequence=
      some (open73,some (100,none,some 100)) ∧
    readAt {doc with days:=some 8}=none ∧
    readAt (seal {doc with days:=some 31})=none ∧
    readAt (seal {doc with days:=some 30})=some (⟨12,41⟩,.pay 73) ∧
    readAt {doc with cal:={closedDays:=[16]}}=some (⟨12,17⟩,.pay 73) ∧
    readAt {doc with noPause:=.unknown}=none ∧ readAt {doc with closed:=.unknown}=none := by
  repeat' first | apply And.intro | rfl

theorem vulnerable :
    due denied {proof151 with dayClosed:=.unknown}=some (open100,none) ∧
    due denied {proof151 with data:={data with noPenalty:=.unknown}}=some (open100,none) ∧
    due denied {proof151 with data:={data with liability:=fun _ => .unknown}}=some (open100,none) ∧
    due denied {proof151 with data:={data with proof:=some {Delay.Trial.loss with finding:=25}}}=
      some (open100,some (150,none,some 150)) ∧
    due denied {proof151 with data:={data with proof:=some {Delay.Trial.loss with
        loss:={Delay.Trial.loss.loss with linked:=false}}}}=
      some (open100,some (150,none,some 150)) ∧
    due (seal {denied with limit:=.additional 100})=some (open100,some (150,some 1,some 100)) ∧
    due (seal {denied with limit:=.includingPrincipal 100})=some (open100,some (150,some 1,some 0)) ∧
    due (seal {denied with limit:=.additional 100}) {proof151 with blame:=.intent}=
      some (open100,some price151) ∧
    due (seal {denied with limit:=.additional 100}) {proof151 with blame:=.unsettled}=
      some (open100,some (150,some 1,none)) ∧
    due {denied with limit:=.additional 100}=none := by
  repeat' first | apply And.intro | rfl

def receipt : Collection :=
  ⟨Delay.debt doc,23,⟨19,9⟩,⟨20,1⟩,.yes,130,Ledger.money 510 20 2 8 120⟩
theorem distinct :
    sensitivity (view (no doc)) small 0 151=some (151,301) ∧
    sensitivity (view (no doc)) small 73 150=some (151,228) ∧
    sensitivity (view (no doc)) small 150 151=some (151,151) ∧
    sensitivity (view (no doc)) small 152 151=none ∧
    band 0 151 0 151=some (151,151) ∧ band 150 0 0 0=some (150,150) ∧
    gross 73 150 150=150 ∧ gross 150 1 1=150 ∧ gross 1 150 150=150 ∧
    collected (view (no doc)) small receipt ⟨20,1⟩=none ∧
    collected (view (no doc)) small receipt ⟨20,2⟩=some (130,120) ∧
    collected (view (no doc)) small {receipt with ordered:=152} ⟨20,2⟩=none ∧
    collected (view (no doc)) small {receipt with effective:=.unknown} ⟨20,2⟩=none ∧
    collected (view (no doc)) small {receipt with finding:=22} ⟨20,2⟩=none ∧
    collected (view (no doc)) small {receipt with transfer:=Ledger.money 510 20 2 9 120} ⟨20,2⟩=none := by
  repeat' first | apply And.intro | rfl

def atGate (pos : Nat) :=
  let x := endOn separate 11
  seal {x with d:={x.d with filing:={x.d.filing with deadline:=.receipt,lastOrdinal:=some pos}}}

theorem cutoff :
    readAt (atGate 2)=some (days,.pay 73) ∧
    readAt (atGate 1)=some (days,.refuse) ∧
    Desk.checks (desk (view (atGate 1))) .late=some false ∧
    readAt (endOn doc 8)=some (days,.refuse) ∧
    position {view (endOn doc 8) with ends:=.submitted}=none ∧
    (run (view {doc with closed:=.unknown}) small).actual=none ∧
    (run (view {doc with chosen:={doc.chosen with made:=⟨20,1⟩}}) small).inSequence=false ∧
    due {doc with chosen:={doc.chosen with made:=⟨20,1⟩}} small=some (open73,some price151) := by
  repeat' first | apply And.intro | rfl



def agreed : Input := {view (endOn (extended (no separate)) 22) with cut:=⟨22,9⟩}
def newer : Terms :=
  let p := Delay.Trial.loss
  let papers : Overdue.PublicationFile.Papers :=
    ⟨{Delay.Trial.papers.place with last:=22},
      ⟨Delay.Trial.place,[⟨7,true,.retailDeposit,1,20,22,20,2500000⟩],none⟩⟩
  let finding := {p with
    origin:=Delay.debt doc,stamp:=⟨20,0⟩,
    loss:={p.loss with units:=151,atTime:=⟨21,4⟩},known:=⟨22,1⟩}
  {small with data:={data with rates:=papers,proof:=some finding}}
theorem agreedDates :
    (run agreed small).consequence=some ({open73 with window:=eighth},none) ∧
    (run agreed newer).consequence=some ({open73 with window:=eighth},some price151) ∧
    (run {agreed with clock:=.reviewOnly} newer).consequence=
      some ({open73 with window:=eighth,stage:=.noDate},none) ∧
    (run {agreed with cut:=⟨23,0⟩} newer).consequence=
      some ({open73 with window:=eighth,stage:=.expired},none) := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Ceiling.Reply.Tests
