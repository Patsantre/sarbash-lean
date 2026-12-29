import Dogma.ImmediateInterview
set_option autoImplicit false
set_option maxHeartbeats 12500000
set_option maxRecDepth 30000
namespace Dogma.Repeat.Immediate.SeriesLink
open Life Life.Ledger Mixed Revision Integrated Common

namespace Samples
open Pilot Check
def requestOf (v : Trigger := .delivery) (g : Basis := .both)
    (r : FilingReview.Reading := .receipt1238) (e : ElectionRule := .recorded) : Question :=
  ⟨3,[⟨4,.yes,false⟩],⟨⟨v,.literal⟩,e,r⟩,.each,g⟩
def heardAt (pos : Nat) (answer : Dogma.Evidence) :=
  given [item 7 answer] ⟨4,pos⟩
def focus (i : Integrated.Request) (s : Packet) (q : Question) :=
  (inquire i s q).toOption.map fun r => r.2.map fun t =>
    (t.lapse,t.choices,t.entries.map fun a =>
      (a.source,a.permitted.refund,a.permitted.regress,a.decision))
def reportedAt (i : Integrated.Request) (s : Packet) (q : Question) :=
  (inquire i s q).toOption.map fun r => r.2.map fun t =>
    t.entries.map fun a => (a.paid,a.received,a.regained,a.document,a.elected,a.decision)
def actualAt (i : Integrated.Request) (s : Packet) (q : Question) :=
  (consult i s q).toOption.map fun r => r.2.map fun b =>
    let z := b.ledger.toOption.bind Except.toOption
    ((z.map fun g => (g.expenses.map fun e =>
      (e.actual.proposed,e.actual.payments.map (·.payment),e.actual.paid,e.file.received,e.returned,e.filedFully))),
      (Hearing.accepts s q b).length)
def twoCosts (aware : Nat) :=
  let i := Pair.Trials.history 2 [Comparison.tick 4 (.paid 4 1 2 1),Comparison.tick 7 (.paid 4 1 2 1)] []
  {i with base:={i.base with awareness:=fun id => some ⟨1,0,⟨some false,some (id==aware)⟩⟩}}
def both (v : Test) (g := Basis.atExpense) : Question :=
  ⟨3,[⟨4,.yes,false⟩,⟨7,.yes,false⟩],⟨⟨.delivery,v⟩,.recorded,.receipt1238⟩,.each,g⟩
def at80 := given [] ⟨1,80⟩

def localMenu (id n : Nat) (r : Test) :=
  (combine (twoCosts id) {Check.request with repeatAt:=n} at80 ⟨.delivery,r⟩).toOption.map
    fun y => y.2.possible.map Rights.regress

def localBoth (id n : Nat) :=
  (compareReadings (twoCosts id) {Check.request with repeatAt:=n} at80 .delivery).toOption.map
    fun y => y.2.2.map fun t => (t.linkedRefund,t.linkedRegress)

theorem staysKnown :
    localBoth 4 4=some [(.shown,.shown)] ∧ localBoth 4 7=some [(.shown,.shown)] ∧
    localMenu 4 4 .unaware=some [false] ∧ localMenu 4 7 .unaware=some [true] ∧
    focus (twoCosts 4) at80 (both .literal)=some [] ∧
    focus (twoCosts 4) at80 (both .unaware)=some [] ∧
    focus (twoCosts 7) at80 (both .unaware .both)=
      some [(true,[.refund],[(4,true,true,.unchosen),(7,true,false,.unchosen)])] ∧
    focus (twoCosts 7) at80 (both .literal)=
      some [(true,[.refund,.repeatRegress],[(4,true,true,.unchosen),(7,true,true,.unchosen)])] ∧
    focus (twoCosts 7) at80 {(both .literal) with costs:=[⟨4,.yes,false⟩]}=some [] := by
  repeat' first | apply And.intro | rfl

def cash := some [([Path.repeatRegress],[5],2,2,0,true)]
def timelyMail := heardAt 7 .yes
def lateMail := heardAt 7 .no
def beforeDelivery := heardAt 6 .yes
def stillOpen := {beforeDelivery with delivered:=⟨.no,.yes⟩}
def usable (h : Bool) :=
  some [(h,[Path.repeatRegress],[(4,true,true,Outcome.due 2 1 2 2)])]

theorem oneClock :
    actualAt (two 2) beforeDelivery (requestOf .dispatch)=some [(cash,0)] ∧
    actualAt (two 2) beforeDelivery (requestOf .delivery)=some [(cash,1)] ∧
    actualAt (two 2) timelyMail (requestOf .delivery)=some [(cash,0)] ∧
    actualAt (two 2) lateMail (requestOf .delivery)=some [(cash,1)] ∧
    actualAt (two 2) (heardAt 7 .unknown) (requestOf .delivery)=some [(cash,1),(cash,0)] ∧
    actualAt (two 2) stillOpen (requestOf .delivery)=some [(cash,0)] ∧
    focus (two 2) stillOpen (requestOf .delivery .atExpense)=usable false ∧
    focus (two 2) timelyMail (requestOf .delivery .atExpense)=usable false ∧
    focus (two 2) lateMail (requestOf .delivery)=usable true ∧
    focus (two 2) lateMail (requestOf .dispatch)=some [] ∧
    Immediate.consistent beforeDelivery timelyMail .delivery=false ∧
    Immediate.consistent stillOpen timelyMail .delivery=true ∧
    Immediate.consistent beforeDelivery lateMail .delivery=false ∧
    Immediate.consistent (heardAt 6 .no) lateMail .delivery=true := by
  repeat' first | apply And.intro | rfl

theorem moneyAndForm :
    actualAt (two 0) beforeDelivery (requestOf .delivery)=
      some [(some [([.repeatRegress],[],0,0,0,true)],1)] ∧
    reportedAt (two 0) beforeDelivery (requestOf .delivery .both .filing1239)=
      some [[(0,0,0,true,some .repeatRegress,.due 2 1 2 2)]] ∧
    reportedAt (two 0) beforeDelivery (requestOf .delivery .both .filing1239 .paymentsOnly)=
      some [[(0,0,0,true,none,.unchosen)]] ∧
    reportedAt (two 0) beforeDelivery (requestOf .delivery)=
      some [[(0,0,0,true,some .repeatRegress,.pending)]] ∧
    reportedAt (two 1) beforeDelivery (requestOf .delivery)=
      some [[(1,1,0,true,some .repeatRegress,.partialReceipt 1 2)]] ∧
    reportedAt (two 1) beforeDelivery (requestOf .delivery .both .proportional)=
      some [[(1,1,0,true,some .repeatRegress,.due 2 1 1 1)]] ∧
    reportedAt (two 1) beforeDelivery (requestOf .delivery .both .firstReceipt)=
      some [[(1,1,0,true,some .repeatRegress,.due 2 1 2 2)]] ∧
    reportedAt (attempt 2 1) (given [] ⟨4,7⟩) (requestOf .delivery)=
      some [[(2,2,1,true,some .repeatRegress,.due 2 1 2 1)]] ∧
    reportedAt (attempt 2 2) (given [] ⟨4,7⟩) (requestOf .delivery)=
      some [[(2,2,2,true,some .repeatRegress,.due 2 1 2 0)]] ∧
    reportedAt (attempt 2 3) (given [] ⟨4,7⟩) (requestOf .delivery)=none := by
  repeat' first | apply And.intro | rfl

theorem twoGrounds :
    focus (two 0) timelyMail (requestOf .delivery .regressOnly .filing1239 .paymentsOnly)=
      some [(false,[.refund],[(4,true,false,.unchosen)])] ∧
    focus (two 0) timelyMail (requestOf .delivery .both .filing1239 .paymentsOnly)=
      some [(false,[],[(4,false,false,.unchosen)])] ∧
    focus (two 0) timelyMail (requestOf .delivery .atExpense .filing1239 .paymentsOnly)=
      some [(false,[.refund,.repeatRegress],[(4,true,true,.unchosen)])] := by
  repeat' first | apply And.intro | rfl

end Samples
end Dogma.Repeat.Immediate.SeriesLink
