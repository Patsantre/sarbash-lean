import Dogma.NoticeLedgerCash
import Dogma.ChannelFacts
set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 32000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.NoticeLedger.Tests
open Life Life.Ledger Mixed Revision Integrated
open Channel.Tests


def sealed : Copy := ⟨⟨.yes,.yes⟩,[],[],false⟩
def indefinite : Copy := {sealed with scope:=⟨.yes,.unknown⟩}
def torn : Copy := {sealed with scope:=⟨.yes,.no⟩,index:=[806]}
def bare : Copy := {torn with index:=[]}
def book (outgoing incoming : Copy) (xs : List Letter := []) : File :=
  ⟨⟨6,80⟩,xs,outgoing,incoming⟩
def lost := book torn sealed
def gapOther := book sealed torn
def denied := book {torn with denies:=true} sealed
def stamped (x : Letter) : Copy := {sealed with index:=[801],papers:=[⟨801,x⟩]}
def loose (x : Letter) (ins : Copy) := book bare ins [x]
def A : Letter := ⟨41,firstGood⟩
def B : Letter := ⟨42,slow1⟩
def doubleReceipt := {sealed with index:=[811,812],papers:=[⟨812,A⟩,⟨811,A⟩]}
def lostPost := loose (post A) sealed
def shown := loose A doubleReceipt
def sent := book (stamped (post A)) torn [post A]
def arrived := book (stamped (post A)) (stamped A) [A]

def data (i f) (v := q) (extra : List Letter := []) :=
  (run i f v extra).toOption.bind fun r => r.2.toOption
def routes (i f) (v := q) (extra : List Letter := []) :=
  (data i f v extra).map fun ts => ts.map fun t =>
    (t.breach,t.together,t.expenses.map fun x =>
      (x.event.source,x.expense,x.event.permitted.refund,x.event.permitted.regress))
def funds (i f) (v := q) :=
  (data i f v).map fun ts => ts.map fun t => t.expenses.map fun x =>
    (x.event.source,x.event.elected,x.event.used.map Model.Recourse.payment,
      x.event.received,x.event.regained,x.event.decision)
def papersError (f : File) := run openCost f q=.error .papers
def unknownPost : Answer := ⟨namedDuty,.unknown,.missed⟩
def unknownGot : Answer := ⟨namedDuty,.missed,.unknown⟩

theorem absenceAndGap :
    facts (book sealed sealed) .dispatch=⟨.no,[],[]⟩ ∧
    facts (book indefinite sealed) .dispatch=⟨.unknown,[],[]⟩ ∧
    facts lost .dispatch=⟨.unknown,[806],[]⟩ ∧
    facts denied .dispatch=⟨.no,[806],[]⟩ ∧
    facts lostPost .dispatch=⟨.yes,[],[post A]⟩ ∧
    facts lostPost .delivery=⟨.no,[],[]⟩ ∧
    facts shown .delivery=⟨.yes,[],[]⟩ ∧
    (examine openCost lost q).1.2=.ok (unknownPost,.error .partialRecord) ∧
    routes openCost lost=some [both100] ∧ routes openCost denied=some [both100] ∧
    routes openCost (book indefinite sealed)=some [both100] ∧
    papersError (book bare sealed) ∧
    audit (book bare sealed)=false ∧ audit lost=true ∧ audit lostPost=true := by
  repeat' first | apply And.intro | rfl

theorem scope :
    routes openCost lost (askFor .receipt1238 .both .delivery .unaware)=some [both100] ∧
    routes openCost lost (askFor .receipt1238 .both .delivery .causal)=some [both100] ∧
    run openCost lost blankDispatch=.ok (unknownPost,.error .partialRecord) ∧
    routes openCost gapOther blankDispatch=some [both100] ∧
    run openCost gapOther q=.ok (unknownGot,.error .partialRecord) ∧
    run openCost gapOther (dispatch .unaware)=.ok (unknownGot,.error .partialRecord) ∧
    run openCost gapOther (dispatch .causal)=.ok (unknownGot,.error .partialRecord) ∧
    run openCost (book torn torn) q=.ok (⟨namedDuty,.unknown,.unknown⟩,.error .partialRecord) ∧
    run openCost (book torn {sealed with scope:=⟨.no,.yes⟩}) q=
      .ok (⟨namedDuty,.unknown,.pending⟩,.error .partialRecord) ∧
    papersError (book {torn with scope:=⟨.conflict,.no⟩} sealed) ∧
    papersError (book {torn with scope:=⟨.yes,.conflict⟩} sealed) := by
  repeat' first | apply And.intro | rfl

theorem samePost :
    routes openCost (book (stamped (post A)) sealed [post A])=some [both100] ∧
    routes openCost (book (stamped (post A)) sealed [post A]) blankDispatch=some [blocked100] ∧
    routes openCost lostPost=some [both100] ∧
    run openCost lostPost blankDispatch=
      .ok (⟨namedDuty,.performed,.missed⟩,.error .partialRecord) ∧
    routes openCost sent blankDispatch=some [blocked100] ∧
    facts sent .delivery=⟨.unknown,[806],[]⟩ ∧
    routes openCost arrived=some [blocked100] ∧
    routes openCost shown=some [blocked100] ∧
    routes openCost shown (askFor .receipt1238 .atExpense)=some [(false,
      [.refund,.repeatRegress],[(102,100,true,true)])] ∧
    routes openCost (loose B (stamped B))=some [both100] ∧
    facts (loose B (stamped B)) .delivery=⟨.yes,[],[]⟩ ∧
    docket openCost 101 (loose B (stamped B)).raw=.ok ⟨namedDuty,.unknown,.missed⟩ := by
  repeat' first | apply And.intro | rfl


theorem contradiction :
    audit shown=true ∧ (entries .dispatch shown.observed)=[post A] ∧
    papersError {shown with outgoing:=sealed} ∧
    papersError {shown with outgoing:={bare with denies:=true}} ∧
    papersError {shown with incoming:=sealed} ∧
    papersError {shown with incoming:={doubleReceipt with denies:=true}} ∧
    papersError {shown with incoming:=stamped {A with key:=42}} ∧
    papersError {shown with incoming:=stamped {A with msg:=notice 11 14 .yes .yes}} ∧
    papersError {shown with incoming:=stamped {A with msg:=wrongRecipient}} ∧
    papersError {shown with outgoing:=stamped (post {A with msg:=notice 15 18 .no .no})} ∧
    papersError {shown with incoming:={doubleReceipt with papers:=[⟨811,A⟩,⟨811,A⟩]}} ∧
    papersError {shown with incoming:={doubleReceipt with index:=[811,812,811]}} ∧
    papersError {shown with incoming:={doubleReceipt with index:=[811,813]}} := by
  repeat' first | apply And.intro | rfl

def paired (m : Message) := loose ⟨41,m⟩ (stamped ⟨41,m⟩)
theorem attack :
    papersError (paired wrongRecipient) ∧
    papersError (paired {firstGood with sender:=11}) ∧
    papersError (paired {firstGood with debt:=74}) ∧
    papersError (paired {firstGood with payment:=102}) ∧
    papersError (paired (notice 9 13 .yes .yes)) ∧
    papersError (paired (notice 14 13 .yes .yes)) ∧
    papersError (paired (notice 13 13 .yes .yes)) ∧
    papersError (paired (notice 11 81 .yes .yes)) ∧
    papersError (paired (notice 82 83 .yes .yes)) ∧
    run openCost (paired (notice 11 12 .yes .yes)) q=.error .notCurrent ∧
    run openCost (paired (notice 10 13 .yes .yes)) q=.error .notCurrent ∧
    run asked shown q=.error .notCurrent ∧
    papersError {shown with observed:=[A,A]} ∧
    papersError {shown with observed:=[A,{B with key:=A.key}]} ∧
    papersError {shown with observed:=[A,{A with key:=43}]} := by
  repeat' first | apply And.intro | rfl



def laterCost (known : Option Bool) :=
  Channel.Tests.request [cleared,Channel.Tests.payment 102 20 44 11 100] (notified:=known) (stamp:=20)

theorem challenge :
    facts sent .delivery=⟨.unknown,[806],[]⟩ ∧
    candidates sent [A]=[[post A],[A]] ∧
    routes (laterCost (some true)) sent blankDispatch=some [] ∧
    routes (laterCost (some true)) sent blankDispatch [A]=some [blocked100] ∧
    routes (laterCost (some false)) sent blankDispatch [A]=some [blocked100] ∧
    routes (laterCost none) sent blankDispatch [A]=some [blocked100,blocked100] ∧
    routes (laterCost (some true)) lost q [A]=some [] ∧
    routes (laterCost (some false)) shown q=some [] ∧
    candidates lost [A]=[[]] ∧ candidates lost [post A]=[[],[post A]] ∧
    candidates denied [post A]=[[]] ∧
    candidates sent [{A with msg:=wrongRecipient}]=[[post A]] ∧
    candidates shown [{A with msg:=notice 11 19 .yes .yes}]=[[A]] ∧
    routes openCost lost q [post A]=some [both100,both100] ∧
    routes openCost lost q [post {A with msg:=wrongRecipient}]=some [both100] := by
  repeat' first | apply And.intro | rfl

def C : Letter := ⟨43,slow2⟩
def pairOf (x y : Letter) : File :=
  book {stamped (post x) with scope:=⟨.yes,.no⟩}
    {sealed with index:=[811,812,813],papers:=[⟨812,x⟩,⟨811,y⟩,⟨813,y⟩]} [x,y]
def lateFile := pairOf B C
def disputed := pairOf ⟨41,x1⟩ ⟨42,x2 .unknown⟩
def filing := askFor .filing1239

theorem cash :
    facts lateFile .dispatch=⟨.yes,[],[post C]⟩ ∧
    (examine paid lateFile q).1.2=
      .ok (⟨namedDuty,.unknown,.missed⟩,.error .partialRecord) ∧
    routes paid lateFile=some [(true,[.repeatRegress],[(102,100,true,true)])] ∧
    funds asked lateFile=some [[(102,some .repeatRegress,[],0,0,.pending)]] ∧
    funds asked lateFile filing=some [[(102,some .repeatRegress,[],0,0,.due 22 11 100 100)]] ∧
    funds partPaid lateFile=some [[(102,some .repeatRegress,[104],40,0,.partialReceipt 40 100)]] ∧
    funds paid lateFile=some [[(102,some .repeatRegress,[104,105],100,0,.due 22 11 100 100)]] ∧
    funds (restored 35) lateFile=
      some [[(102,some .repeatRegress,[104,105],100,35,.due 22 11 100 65)]] ∧
    funds endCash lateFile=
      some [[(102,some .repeatRegress,[104,105],100,100,.due 22 11 100 0)]] ∧
    data (restored 35) lateFile=data (restored 35) (pairOf C B) := by
  repeat' first | apply And.intro | rfl

def maybeArrived : Answer := ⟨namedDuty,.performed,.unknown⟩
def impossible := paired (notice 11 13 .yes .conflict)
theorem alternatives :
    routes costs disputed atCost=some [bothFees,splitMenu] ∧
    possible costs disputed atCost [] .repeatRegress=.ok (maybeArrived,.ok true) ∧
    assured costs disputed atCost [] .repeatRegress=.ok (maybeArrived,.ok false) ∧
    assured costs disputed atCost [] .refund=.ok (maybeArrived,.ok true) ∧
    routes costs disputed q=some [] ∧
    assured costs disputed q [] .refund=.ok (maybeArrived,.ok false) ∧
    routes (opp (some false)) lost=some [(true,[],[(102,100,false,false)])] ∧
    routes (opp none) lost=some [(true,[],[(102,100,false,false)]),both100] ∧
    run openCost impossible q=.ok (⟨namedDuty,.performed,.conflict⟩,.error .clash) ∧
    routes openCost (pairOf ⟨41,x1⟩ ⟨42,x2 .yes⟩) q=some [blocked100] := by
  repeat' first | apply And.intro | rfl

private theorem realized {i : Integrated.Request} {f : File} {v : Question}
    {extra xs : List Letter} {u : Answer} {b : Bool} {t : Moment}
    (out : run i f v extra=.ok (u,decisions i f v extra u.duty))
    (ok : sufficient f v=true)
    (j : decide (xs ∈ scenarios i f v extra u.duty)=true)
    (ne : (Channel.choices i (f.packet xs) v).isEmpty=false)
    (ev : Before f.cut t .delivery (entries .delivery xs) ↔ b=true) :
    ∃ z ys k, Permitted i f v extra z u xs ys k ∧ Bundle.occurred f.cut t .delivery ys=b := by
  obtain ⟨a,r,_⟩ := (run_iff ..).mp out
  have member {α : Type} {l : List α} (m : l.isEmpty=false) : ∃ e, e ∈ l := by
    cases l with
    | nil => contradiction
    | cons => exact ⟨_,.head _⟩
  obtain ⟨d,p⟩ := member ne
  obtain ⟨z,ys,k,h,_⟩ := (scenario_iff i f v extra u xs d).mp
    ⟨a,r,(sufficient_iff ..).mp ok,of_decide_eq_true j,p⟩
  exact ⟨z,ys,k,h,Bool.eq_iff_iff.mpr
    ((observation h.2.2.2.1.2.1 h.2.2.2.2.2.2.1 t .delivery).trans ev)⟩


theorem bothHistories (b : Bool) :
    ∃ xs z ys k, Permitted (laterCost none) sent blankDispatch [A] z maybeArrived xs ys k ∧
      Bundle.occurred sent.cut ⟨6,20⟩ .delivery ys=b := by
  cases b
  · refine ⟨[post A],realized rfl rfl rfl rfl ?_⟩
    change Before sent.cut ⟨6,20⟩ .delivery [] ↔ false=true
    simp [Before]
  · refine ⟨[A],realized rfl rfl rfl rfl ?_⟩
    exact ⟨fun _ => rfl,fun _ => ⟨A,.head _,⟨⟨6,13⟩,.yes⟩,rfl,rfl⟩⟩

def realCash : Channel.Decision :=
  ⟨true,[.repeatRegress],[⟨⟨102,[],[credit 104,credit 105],100,100,35,true,
    some .repeatRegress,⟨true,true⟩,.due 22 11 100 65⟩,22,11,100,0⟩]⟩

set_option maxHeartbeats 1800000 in
theorem witness65 :
    ∃ z xs ys k, Permitted (restored 35) lateFile q [] z
      ⟨namedDuty,.unknown,.missed⟩ xs ys k ∧
      (showCase (restored 35) lateFile q xs ys k).together=[.repeatRegress] ∧
      ∃ x ∈ (showCase (restored 35) lateFile q xs ys k).expenses,
        x.event.source=102 ∧ ReturnToDebtor.claim x q.plan.trigger 22 11 100 65 := by
  apply (NoticeLedger.due_iff (restored 35) lateFile q [] ⟨namedDuty,.unknown,.missed⟩
    (fun t => t.together=[.repeatRegress]) 102 22 11 100 65).mp
  exact ⟨realCash,⟨[realCash],rfl,.head _⟩,rfl,_,.head _,rfl,rfl⟩

end Dogma.Repeat.Immediate.SeriesLink.Inbox.NoticeLedger.Tests
