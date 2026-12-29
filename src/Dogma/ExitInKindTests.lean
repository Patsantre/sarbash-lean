import Dogma.ExitInKindReturn
import Dogma.PenaltyPrincipal
import Dogma.CoverOptionsTests

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

namespace Dogma.ExitInKind.Tests
open Redress Redress.Release
open Redress.Release.Penalty.Series (Row)
open Redress.Release.Sign.Tests (pos)
open Redress.Release.Court.Missing (suit order)
open Redress.Release.Worth.Ending (Review Finding)

def post (y : Item Delivery) (paper := 0) : Row :=
  ⟨y.uid,y.deal,y.time,paper,true,y.what⟩

namespace D2235

def terms : Unilateral.Question :=
  ⟨⟨7,⟨1,true,true⟩,⟨0,true,true⟩⟩,.leave,[⟨7,1,.leave,.agreement⟩],[],false⟩

def letter : Letter :=
  ⟨terms,⟨41,7,pos 4,⟨1,0,.leave⟩⟩,7,true,true,true,false⟩
def paid := Exchange.sent order.cash 40 13 ⟨1,2⟩
def sale : Matter := ⟨suit,[post paid],some letter,none⟩
def price : Counter := ⟨order.cash,true,1,none⟩
def known (n : Nat) : Item Review := ⟨42,7,pos 5,41,13,0,1,n,true⟩
def accounting (n : Nat) := {price with record:=some (known n)}
def without := {letter with question:={terms with lawsAndTerms:=[]}}
def agreed := some (Cause.refusal,pos 4)
def stopped : Decision := ⟨agreed,.no⟩
def stillDue : Decision := ⟨none,.yes⟩
def denied : Report := ⟨stillDue,0,.noNotice,.no⟩
def back (n : Nat) : Bond := ⟨13,7,13,.enrichment,0,1,.doAct,.money 1,n⟩



theorem agreedExit :
    effective suit (pos 4) letter.delayNotice=false ∧
    after suit (pos 4) (some letter.delayNotice) none .no false=.yes ∧
    refundable suit order.cash (pos 4) letter.delayNotice true [paid]=0 ∧
    limit suit letter (pos 4)=some 0 ∧ limit suit without (pos 4)=none ∧
    run sale price (pos 3)=some denied ∧
    run sale price (pos 4)=some ⟨stopped,40,.unverified,.no⟩ ∧
    run {sale with letter:=some without} price (pos 4)=some denied ∧
    run sale (accounting 0) (pos 4)=some ⟨stopped,40,.unverified,.no⟩ ∧
    run sale (accounting 0) (pos 5)=some ⟨stopped,40,.due (back 40) ⟨0,40,0⟩,.no⟩ ∧
    run {sale with letter:=some without} (accounting 0) (pos 5)=some denied := by
  repeat' first | apply And.intro | rfl

def atTime (n : Nat) := {letter with note:={letter.note with time:=pos n}}
def changed (l : Letter) := evaluate {sale with letter:=some l} (pos 4)

theorem guards :
    changed (atTime 5)=some stillDue ∧
    changed {letter with reached:=false}=some stillDue ∧
    changed {letter with procedure:=false}=some stillDue ∧
    changed {letter with debt:=8}=some stillDue ∧
    changed {letter with note:={letter.note with deal:=8}}=some stillDue ∧
    changed {letter with note:={letter.note with what:=⟨1,4,.leave⟩}}=some stillDue ∧
    changed {letter with note:={letter.note with what:=⟨0,1,.leave⟩}}=some stillDue ∧
    changed {letter with note:={letter.note with what:=⟨1,0,.alter⟩}}=some stillDue ∧
    changed {letter with question:={terms with prior:=true}}=some stillDue ∧
    changed {letter with question:={terms with c:={terms.c with second:=⟨0,false,false⟩}}}=some stillDue ∧
    changed {letter with delay:=false}=some stopped ∧
    changed {letter with note:={letter.note with uid:=13}}=none ∧
    evaluate {sale with letter:=none} (pos 4)=some stillDue ∧
    evaluate {sale with suit:={suit with completed:=some (pos 4)}} (pos 4)=some ⟨none,.no⟩ ∧
    evaluate {sale with rows:=sale.rows++[post (Exchange.sent order.lot 1 19 (pos 3))]}
      (pos 4)=some ⟨none,.no⟩ := by
  repeat' first | apply And.intro | rfl

def delay := {without with lostByDelay:=true}
def cap (ys : List (Item Delivery)) (l:=letter) :=
  (run {sale with letter:=some l,rows:=ys.map fun y => post y} price (pos 6)).map Report.ceiling

theorem advance :
    effective suit (pos 3) delay.delayNotice=false ∧
    effective suit (pos 4) delay.delayNotice=true ∧
    changed delay=some stopped ∧ changed {delay with delay:=false}=some stillDue ∧
    cap [paid] delay=some 40 ∧ cap [paid]=some 40 ∧ cap []=some 0 ∧
    cap [{paid with time:=pos 5}]=some 0 ∧ cap [{paid with time:=pos 4}]=some 0 ∧
    cap [{paid with what:={paid.what with recipient:=4}}]=some 0 ∧
    cap [{paid with what:={paid.what with forKey:=7}}]=some 0 ∧
    cap [paid,paid]=none ∧
    cap [paid,Exchange.sent order.cash 80 20 (pos 1)]=some 100 ∧
    run sale {price with interlocked:=false} (pos 4)=some ⟨stopped,0,.outside,.no⟩ ∧
    run {sale with rows:=[{post paid with what:={(post paid).what with reached:=false}}]}
      price (pos 4)=some ⟨stopped,0,.notShown,.no⟩ := by
  repeat' first | apply And.intro | rfl

def refundAt (n u : Nat) := post (Exchange.sent (back 40) n (70+u) (pos u))
def refundTest (p : Counter) (x := sale) :=
  (run x p (pos 10)).map Report.restitution

theorem restitution :
    refundTest price=some .unverified ∧
    refundTest (accounting 40)=some .notShown ∧
    refundTest (accounting 41)=some .conflicting ∧
    refundTest {price with record:=some {known 0 with what:={(known 0).what with atExpense:=false}}}
      =some .notShown ∧
    refundTest {price with record:=some {known 0 with what:={(known 0).what with event:=99}}}
      =some .conflicting ∧
    refundTest {price with record:=some {known 0 with what:={(known 0).what with receipt:=99}}}
      =some .conflicting ∧
    refundTest (accounting 10) {sale with rows:=sale.rows++[refundAt 20 3,refundAt 8 6]}
      =some .conflicting ∧
    refundTest (accounting 10) {sale with rows:=sale.rows++[refundAt 8 6]}
      =some (.due (back 30) ⟨8,22,0⟩) ∧
    run {sale with rows:=sale.rows++[refundAt 40 6]} (accounting 0) (pos 10)
      =some ⟨stopped,40,.due (back 40) ⟨40,0,0⟩,.no⟩ := by
  repeat' first | apply And.intro | rfl

end D2235

namespace D2236
open Redress.Release.Penalty
open Redress.Release.Penalty.Series.Trial (wire fine capital)
open Redress.Release.Penalty.Tests (account cut fee payment own plain)
open Forfeit.Trials (allDays)



def trial (a : Series.Award) (xs : List Row) : Matter :=
  ⟨a.suit,xs,none,some ⟨a,some (account,allDays)⟩⟩
def once (q : Clause) := trial (Series.award account q) [Series.row q]
def instanceAt (i n : Nat) :=
  {fee with terms:={fee.terms with atTime:=⟨3,2⟩},cash:={payment n with time:=⟨3,i⟩}}
def inactive := some (Decision.mk none .yes)
def paidAtPos (k : Nat) := some (Decision.mk (some (.fee,⟨3,k⟩)) .no)

theorem paymentEdge :
    evaluate (once (instanceAt 1 30)) cut=inactive ∧
    evaluate (once (instanceAt 2 30)) cut=paidAtPos 2 ∧
    evaluate (once (instanceAt 3 30)) cut=paidAtPos 3 ∧
    evaluate (once {instanceAt 3 30 with reached:=false}) cut=inactive ∧
    evaluate (once (instanceAt 3 29)) cut=inactive ∧
    evaluate (once {instanceAt 3 30 with terms:={(instanceAt 3 30).terms with k:=4}}) cut=inactive ∧
    evaluate (once plain) cut=inactive ∧
    evaluate (once (instanceAt 3 30)) cut .conflict=some ⟨some (.fee,⟨3,3⟩),.conflict⟩ ∧
    Series.principal fine (once (instanceAt 3 30)).rows cut=0 := by
  repeat' first | apply And.intro | rfl

def part := wire 91 2 12
def last (n : Nat) := wire 92 3 n
def parts (n : Nat) := trial fine [part,last n]
def nilCharge := {fine with terms:={fine.terms with intent:=.ordinary}}
def disbursed (n : Nat) := trial nilCharge (parts n).rows

theorem portions :
    evaluate (parts 18) ⟨3,2⟩=inactive ∧
    evaluate (parts 18) ⟨3,3⟩=paidAtPos 3 ∧
    evaluate (parts 18) cut=paidAtPos 3 ∧
    evaluate (parts 17) cut=inactive ∧
    evaluate (parts 19) cut=inactive ∧
    evaluate (trial fine [wire 91 2 29]) cut=inactive ∧
    evaluate (trial fine [wire 91 2 30]) cut=paidAtPos 2 ∧
    evaluate (trial fine [part,wire 91 3 18]) cut=none ∧
    evaluate (trial fine [last 18,part]) cut=none ∧
    evaluate (trial fine [capital 1 1000,wire 93 2 12,last 18]) cut=some ⟨none,.no⟩ ∧
    Series.Trial.statement (parts 17).rows cut=some ⟨29,1,0⟩ ∧
    Series.Trial.statement (parts 18).rows cut=some ⟨30,0,0⟩ ∧
    Series.principal fine (parts 18).rows cut=0 := by
  repeat' first | apply And.intro | rfl

def changed (e : Series.Row) := evaluate (trial fine [part,e]) cut

theorem falsify :
    changed {last 18 with what:={(last 18).what with reached:=false}}=inactive ∧
    changed {last 18 with what:={(last 18).what with paper:=51}}=inactive ∧
    changed {last 18 with what:={(last 18).what with cash:={ (last 18).what.cash with recipient:=9}}}
      =inactive ∧
    changed {last 18 with time:=⟨3,2⟩}=none ∧
    changed {last 18 with time:=⟨6,1⟩}=inactive ∧
    evaluate (trial {fine with terms:={fine.terms with both:=false}} (parts 18).rows) cut=inactive ∧
    evaluate (trial {fine with terms:={fine.terms with atTime:=⟨3,3⟩}} (parts 18).rows) cut=inactive ∧
    evaluate (trial {fine with fine:={fine.fine with units:=29}} (parts 17).rows) cut=none ∧
    evaluate {parts 18 with suit:=suit} cut=none ∧
    evaluate (disbursed 18) cut=inactive := by
  repeat' first | apply And.intro | rfl

def clause : Injury.Selection.Source := ⟨.clause 1,4,7,.yes,.exclusive⟩
def reverseSide : Counter := ⟨⟨17,4,7,.agreement,3,2,.doAct,.money 1,100⟩,true,1,none⟩
def readBoth (x : Matter) (src : Option Injury.Selection.Source) :=
  (run x reverseSide cut src).map fun z => (z.original.inKind,z.exclusiveTerm)

def event : Injury.Selection.Event := ⟨own.obligation,16,⟨1,1⟩,.defective⟩

theorem analogy :
    readBoth (parts 18) none=some (.no,.no) ∧
    readBoth (parts 18) (some clause)=some (.no,.yes) ∧
    readBoth (disbursed 18) none=some (.yes,.no) ∧
    readBoth (disbursed 18) (some clause)=some (.yes,.yes) ∧
    readBoth (parts 17) (some clause)=some (.yes,.yes) ∧
    readBoth (parts 18) (some {clause with applies:=.unknown})=some (.no,.unknown) ∧
    readBoth (parts 18) (some {clause with affected:=8})=some (.no,.no) ∧
    readBoth (parts 18) (some {clause with deal:=7})=some (.no,.no) ∧
    lossLimits (disbursed 18) cut event (some clause) (some 50)=[(.exclusive,30,some 0)] ∧
    lossLimits (parts 18) cut event (some clause) (some 50)=[(.exclusive,30,some 0)] ∧
    lossLimits (parts 18) cut event none (some 50)=[(.offset,30,some 20)] ∧
    lossLimits (parts 18) cut event (some {clause with applies:=.unknown}) (some 50)=
      [(.offset,30,some 20),(.exclusive,30,some 0)] ∧
    lossLimits (parts 18) cut {event with obligation:=order.lot} (some clause) (some 50)=[] := by
  repeat' first | apply And.intro | rfl
end D2236

namespace Mixed
open D2235 (sale price paid accounting stopped back refundAt)
open Redress.Release.Penalty.Series (Award principal)
def sanction : Bond := ⟨11,7,7,.derived 7,0,1,.doAct,.money 1,30⟩
def deal : Award :=
  ⟨suit,sanction,11,⟨25,7,0,1,pos 1,true,.substitute,.money 1,30,false⟩,1⟩
def wire (id n k : Nat) := post (Exchange.sent sanction n id (pos k)) 25
def common (n k : Nat) : Matter :=
  {sale with rows:=[post paid,wire 51 12 2,wire 52 n k],charge:=some ⟨deal,none⟩}
def view (n k : Nat) := run (common n k) (accounting 0) (pos 8)
def rule : Injury.Selection.Source := ⟨.clause 25,7,7,.yes,.exclusive⟩



theorem chronology :
    view 18 3=some ⟨⟨some (.fee,pos 3),.no⟩,0,.noNotice,.no⟩ ∧
    view 18 4=some ⟨⟨some (.simultaneous,pos 4),.no⟩,0,.unverified,.no⟩ ∧
    view 18 6=some ⟨stopped,40,.due (back 40) ⟨0,40,0⟩,.no⟩ ∧
    view 17 3=some ⟨stopped,40,.due (back 40) ⟨0,40,0⟩,.no⟩ ∧
    run (common 17 3) (accounting 0) (pos 8) (some rule)=
      some ⟨stopped,40,.due (back 40) ⟨0,40,0⟩,.yes⟩ ∧
    evaluate {common 17 3 with letter:=none} (pos 8)=some D2235.stillDue ∧
    evaluate {common 18 3 with letter:=none} (pos 8)=some ⟨some (.fee,pos 3),.no⟩ ∧
    principal deal (common 18 3).rows (pos 8)=0 := by
  repeat' first | apply And.intro | rfl

def mixed := {common 17 3 with rows:=(common 17 3).rows++[refundAt 1 7]}
def collision := {deal with fine:={sanction with key:=13},named:=13}

theorem separation :
    run mixed (accounting 0) (pos 8)=some ⟨stopped,40,.due (back 40) ⟨1,39,0⟩,.no⟩ ∧
    evaluate {mixed with letter:=none} (pos 8)=some D2235.stillDue ∧
    run {mixed with charge:=some ⟨collision,none⟩} (accounting 0) (pos 8)=
      some ⟨stopped,40,.conflicting,.no⟩ ∧
    run {sale with rows:=[post paid,wire 41 30 3]} price (pos 4)=none := by
  repeat' first | apply And.intro | rfl
end Mixed

namespace D2235
open Redress.Release.Worth.Ending
open Redress.Release.Worth.Ending.Tests (notice history initial judge file record)



def fromCover (r : Request) (ys : Exchange.Batch.Entries) : Matter :=
  let t := pos 10
  let x := question r.a
  let l := r.a.notice.map fun e =>
    Letter.mk without.question ⟨e.uid,e.deal,e.time,e.what.byWhom,e.what.toWhom,.leave⟩
      e.what.forKey (e.what.received==e.time) (proper r.a ys t)
      (Sign.related x) (Delay.Need.option (Sign.frame x) t)
  ⟨suit,ys.map fun y => post y,l,none⟩

def readCover (r : Request) (ys := history) :=
  (run (fromCover r ys) {price with record:=r.record} (pos 10)).map Report.restitution

def figures (n : Nat) (ys := history) :=
  match readCover (file n) ys with
  | some (.due b a) => some (b.key,b.debtor,b.creditor,b.units,a.credited,a.openAmount,a.extra)
  | _ => none

theorem returnEdge :
    decision notice history (pos 4)=true ∧
    figures 69=judge (file 69) history ∧ figures 69=some (10,0,1,31,30,1,0) ∧
    figures 70=judge (file 70) history ∧ figures 70=some (10,0,1,30,30,0,0) ∧
    figures 71=judge (file 71) history ∧ figures 71=some (10,0,1,29,29,0,1) ∧
    figures 69 initial=some (10,0,1,31,0,31,0) ∧
    readCover {file 69 with record:=some {record 69 with what:={(record 69).what with who:=1}}}
      =some .conflicting ∧
    readCover {file 69 with record:=none}=some .unverified ∧
    Options.Tests.allowed {notice with cause:=.unknown}=[true,false] ∧
    Options.Tests.allowed {notice with cause:=.conflict}=[] := by
  repeat' first | apply And.intro | rfl
end D2235


theorem witnesses :
    Valid D2235.sale (pos 4) ∧ Ready D2235.sale (pos 4) ∧
    ByNotice D2235.sale (pos 4) (pos 4) ∧
    Title D2235.sale (D2235.accounting 0) (pos 4) (pos 5) (D2235.back 40) ∧
    Valid (D2236.parts 18) Penalty.Tests.cut ∧
    ByFee (D2236.parts 18) Penalty.Tests.cut ⟨3,3⟩ ∧
    ¬Ends (D2236.parts 17) Penalty.Tests.cut := by
  have g := (withReturn_iff D2235.sale (D2235.accounting 0) (pos 5) none
    (pos 4) (D2235.back 40) ⟨0,40,0⟩).mp
    ⟨⟨D2235.stopped,40,.due (D2235.back 40) ⟨0,40,0⟩,.no⟩,rfl,rfl,rfl⟩
  have d := (automaticFee_iff (D2236.parts 18) Penalty.Tests.cut ⟨3,3⟩).mp rfl
  have a := (outcome_iff (D2236.parts 17) Penalty.Tests.cut .no D2235.stillDue).mp rfl
  exact ⟨(valid_iff ..).mp ⟨none,rfl⟩,
    ⟨(Nature.admits_iff ..).mp rfl,(received_iff ..).mp rfl⟩,
    ⟨D2235.letter,rfl,(trigger_iff ..).mp rfl,rfl⟩,g.2.2.2.1,d.1,d.2.1,a.2.1⟩

end Dogma.ExitInKind.Tests
