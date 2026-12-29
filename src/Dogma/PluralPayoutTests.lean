import Dogma.PluralPayoutBridge
import Dogma.PluralOneTests
import Dogma.GPair

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
namespace Dogma.Plural.Payout.Tests
open Active.Trials (wire)
open External External.Schedule ShareBack
open External.Schedule.Expense (Request)

def first := wire 31 20 5 10 2 10
def second := wire 32 21 7 10 4 10
def solo : Request :=
  ⟨External.Tests.hist (Expense.Tests.tri 12) [first,second],10,20,.yes,.yes,[],[]⟩

def mixed (c : External.Case) : Request :=
  let b := {c.atDebt.debt with holders:={agreed:=false}}
  let y := {c with atDebt:={c.atDebt with debt:=b}, owners:=some ⟨7,17,.holders,[(20,5),(21,7)],.law,true⟩}
  {solo with x:={solo.x with c:=y}}

def divided := mixed solo.x.c
def two := mixed (External.Tests.sides 12)
def withCash (r : Request) (ws : List Active.Wire) := {r with x:={r.x with cash:=ws}}
def cut (r : Request) (i : Nat) := {r with x:={r.x with asOf:=⟨10,i⟩}}


theorem mixedHolders :
    Expense.duty divided=Expense.duty solo ∧ divided.x.cash=solo.x.cash ∧
    fromAll divided.x.c=true ∧ toAll divided.x.c=false ∧
    ticks divided.x.c 10 20=some 5 ∧ ticks divided.x.c 10 21=some 7 ∧
    Schedule.balance divided.x 11 20=some 0 ∧ Schedule.balance divided.x 12 21=some 0 ∧
    watch divided.x 10 20 (Portion.payer 10)=some 5 ∧
    watch divided.x 10 21 (Portion.payer 10)=some 7 ∧
    Expense.initial divided 11=none ∧ Expense.initial {divided with holder:=21} 12=none ∧
    Passive.ready ⟨Expense.duty divided,{agreed:=true}⟩=false := by
  repeat' first | apply And.intro | rfl

def pair : Request :=
  let f := money ⟨⟨2,[3]⟩,⟨1,[]⟩,.another⟩ 12
  let b : Active.Debt := {file:=f,holders:={},payers:={enterprise:=true}}
  let c : External.Case := {atDebt:={debt:=b,due:=⟨1,1⟩}}
  ⟨{c:=c,asOf:=⟨1,4⟩,cash:=[wire 3 1 5 1 3 3,wire 4 1 7 1 4 3],complete:=.yes},
    3,1,.yes,.yes,[],[]⟩



def smallPair := Bridge.entry pair

theorem localPair :
    smallPair=⟨⟨money ⟨⟨2,[3]⟩,⟨1,[]⟩,.another⟩ 12,{enterprise:=true}⟩,3,⟨1,4⟩,
      [⟨3,17,⟨1,3⟩,⟨7,.paid 3 1 (.money 1) 5⟩⟩,⟨4,17,⟨1,4⟩,⟨7,.paid 3 1 (.money 1) 7⟩⟩],
      .yes,.ordinary⟩ ∧
    (Fraction.Cash.inspect smallPair .yes []).map (fun z => (z.people,z.each.integer))=
      some ([2],some 6) ∧
    Fraction.integerTable smallPair=some (.costs [(2,6)]) := by
  exact ⟨rfl,rfl,rfl⟩

theorem common : Bridge.Common pair :=
  ⟨(scope_iff ..).mp ⟨rfl,(checked ..).mp rfl⟩,rfl,rfl,rfl,rfl⟩

def single := withCash pair [wire 3 1 12 1 3 3]

theorem oneOrTwo :
    run pair=some ⟨⟨12,12,0,0⟩,some (.ordinary ⟨⟨12,2⟩,[2],⟨12,2⟩,⟨12,2⟩⟩)⟩ ∧
    run pair=run single ∧ (claim pair 2).bind Ratio.integer=some 6 ∧
    claim pair 3=none ∧ claim pair 1=none ∧
    cash pair=Fraction.Cash.inspect smallPair .yes [] ∧
    run {pair with x:={pair.x with asOf:=⟨1,3⟩}}=some ⟨⟨5,5,0,7⟩,none⟩ := by
  repeat' first | apply And.intro | rfl

theorem twoThenThree :
    run two=some ⟨⟨12,12,0,0⟩,some (.ordinary ⟨⟨12,2⟩,[11],⟨12,2⟩,⟨12,2⟩⟩)⟩ ∧
    (claim two 11).bind Ratio.integer=some 6 ∧
    run divided=some ⟨⟨12,12,0,0⟩,some (.ordinary ⟨⟨12,3⟩,[11,12],⟨12,3⟩,⟨24,3⟩⟩)⟩ ∧
    (burden divided 10).bind Ratio.integer=some 4 ∧
    (claim divided 11).bind Ratio.integer=some 4 ∧
    (claim divided 12).bind Ratio.integer=some 4 ∧
    (cash divided).bind (fun s => s.together.integer)=some 8 ∧
    claim divided 10=none ∧ claim divided 20=none ∧ claim divided 42=none ∧
    claim divided 11=BurdenSeveral.Portions.initial divided 11 ∧
    run {divided with holder:=21}=run divided ∧ run {divided with holder:=22}=none ∧
    run solo=run divided ∧ rights solo=[20] ∧ rights divided=[20,21] := by
  repeat' first | apply And.intro | rfl

def late := {second with time:=⟨10,5⟩}
def misdirected := {second with what:={second.what with recipient:=20}}
def diverted := withCash divided [first,misdirected]
def moved := withCash divided [first,late]

theorem differentMoment :
    run (cut divided 1)=some ⟨⟨0,0,0,12⟩,none⟩ ∧
    run (cut divided 3)=some ⟨⟨5,5,0,7⟩,none⟩ ∧
    run (cut divided 4)=run divided ∧ run (cut moved 4)=run (cut divided 3) ∧
    run (cut moved 5)=run divided ∧ run (withCash divided [second,first])=none ∧
    run (withCash divided [first,{second with time:=first.time}])=none := by
  repeat' first | apply And.intro | rfl


theorem wrongHolder :
    sent diverted=sent divided ∧ External.valid diverted.x=true ∧
    Schedule.balance diverted.x 12 20=some 0 ∧ Schedule.balance diverted.x 12 21=some 7 ∧
    run diverted=some ⟨⟨12,5,0,7⟩,none⟩ ∧
    run (withCash solo [first,misdirected])=run solo ∧
    run (withCash divided [first,{second with what:={second.what with recipient:=99}}])=none ∧
    run (withCash divided [first,{second with deal:=18}])=run (cut divided 2) ∧
    run (withCash divided [first,{second with what:={second.what with forKey:=8}}])=run (cut divided 2) := by
  repeat' first | apply And.intro | rfl

def extra := wire 33 21 7 10 6
def crossed := withCash divided [first,{second with what:={second.what with giver:=11}}]

theorem noDouble :
    run (withCash divided [first,second,second])=none ∧
    run (withCash divided [first,second,{extra with uid:=31}])=none ∧
    run (withCash divided [first,{second with uid:=31}])=none ∧
    run (withCash divided [first,second,extra])=
      some ⟨⟨19,12,0,0⟩,some (.ordinary ⟨⟨12,3⟩,[11,12],⟨12,3⟩,⟨24,3⟩⟩)⟩ ∧
    cash (withCash divided [first,second,extra])=cash divided ∧
    run crossed=some ⟨⟨5,5,7,0⟩,none⟩ ∧
    run {crossed with payer:=11}=some ⟨⟨7,7,5,0⟩,none⟩ ∧
    run {crossed with payer:=12}=some ⟨⟨0,0,12,0⟩,none⟩ ∧
    run (withCash divided [first,second,wire 33 21 7 10 6 11])=run divided ∧
    run {divided with internal:=[Bridge.row first]}=some ⟨⟨12,12,0,0⟩,none⟩ := by
  repeat' first | apply And.intro | rfl

def term (pos : Nat) (who := 10) : Contract.Deed :=
  ⟨Expense.duty divided,who,⟨10,pos⟩,.price [(11,8),(10,4),(12,0)]⟩
def sign (d : Contract.Deed) (ps : List Person := [12,10,11]) :=
  {divided with signatures:=Expense.Tests.sign d ps}
def internal : Passive.Step := ⟨71,17,⟨10,6⟩,⟨7,.paid 11 10 (.money 1) 1⟩⟩

theorem conditions :
    run (sign (term 1))=some ⟨⟨12,12,0,0⟩,some (.agreed (term 1) (.costs [(11,8),(12,0)]))⟩ ∧
    award (sign (term 6))=some (.agreed (term 6) (.costs [(11,8),(12,0)])) ∧
    award (cut (sign (term 6)) 5)=award divided ∧
    cash (sign (term 6))=none ∧ run (sign (term 6) [10,11,21])=run divided ∧
    run (sign (term 6 11))=run divided ∧
    award {divided with signatures:=(sign (term 6)).signatures++(sign (term 1)).signatures}=none ∧
    award (sign {term 6 with duty:={Expense.duty divided with face:=13}})=none ∧
    run {divided with expense:=.unknown}=some ⟨⟨12,12,0,0⟩,none⟩ ∧
    award {divided with full:=.unknown}=none ∧
    run {divided with x:={divided.x with complete:=.unknown}}=none ∧
    run {divided with internal:=[internal]}=some ⟨⟨12,12,0,0⟩,none⟩ ∧
    run (cut {divided with internal:=[internal]} 5)=run divided ∧
    award {divided with internal:=[{internal with uid:=31,what:={internal.what with which:=8}}]}=none := by
  repeat' first | apply And.intro | rfl

def fractional (scale : Nat) :=
  let c := Expense.Tests.tri 7 scale
  let b := {c.atDebt.debt with holders:={}}
  let d := {c with atDebt:={c.atDebt with debt:=b}}
  {divided with x:=External.Tests.hist d [wire 31 20 7 10 2,wire 32 21 7 10 4]}

def bookExample : Request :=
  let b : Active.Debt := {file:={trio with face:=1200},holders:={},payers:={enterprise:=true}}
  let c : External.Case := {atDebt:={debt:=b,due:=⟨1,1⟩}}
  {solo with x:=External.Tests.hist c [wire 1 20 1200 10 1]}

theorem exactAmounts :
    (burden bookExample 10).bind Ratio.integer=some 400 ∧
    (claim bookExample 11).bind Ratio.integer=some 400 ∧
    (claim bookExample 12).bind Ratio.integer=some 400 ∧
    (cash bookExample).bind (fun s => s.together.integer)=some 800 ∧
    run (fractional 2)=some ⟨⟨14,14,0,0⟩,some (.ordinary ⟨⟨7,3⟩,[11,12],⟨7,3⟩,⟨14,3⟩⟩)⟩ ∧
    (claim (fractional 2) 11).bind Ratio.integer=none ∧
    run (fractional 1)=none ∧ run (fractional 0)=none ∧
    run {solo with x:={solo.x with c:=External.Tests.sides 12 false true}}=none := by
  repeat' first | apply And.intro | rfl

def demand (t : Option Nat) (proof := Evidence.yes) :=
  {solo with x:={solo.x with letters:=[Active.Mail.Tests.ask 20 72 3 t proof]}}



theorem sameCalendar :
    watch solo.x 10 20 (Portion.payer 10)=some 12 ∧
    watch solo.x 10 21 (Portion.payer 10)=some 12 ∧
    (ledger solo).map Ledger.used=some 12 ∧
    run (demand (some 5))=run solo ∧
    run (demand (some 3))=some ⟨⟨12,5,0,7⟩,none⟩ ∧
    run (demand none .unknown)=none ∧
    claim solo 11=Expense.initial solo 11 ∧
    award (Expense.Tests.agree Expense.Tests.actual)=some
      (.agreed Expense.Tests.actual (.costs [(11,8),(12,0)])) := by
  repeat' first | apply And.intro | rfl

namespace IntegratedCheck
open Revision Revision.PlanCheck.Tests



def journalOf (r : Request) :=
  let es := r.x.cash.map fun w =>
    pay w.uid w.what.giver w.what.units w.what.recipient w.what.giver
  let i := input (Expense.duty r).face (ev 2 (.agreed .creditorAndIncoming false false)::es)
    [] (doc (some .equalPair) {shares:=.equal})
  Integrated.Tests.recorded i (r.x.cash.map fun w => ⟨w.uid,.credited,.equalPair⟩)

def old (r : Request) (p : Integrated.Policy) (j : Nat) :=
  (Integrated.evaluate (journalOf r) p).toOption.map fun z =>
    (z.answer.principal.book.remaining,z.answer.principal.book.cash,z.answer.review j .equalPair)

theorem journal :
    old single Integrated.journal 3=some (0,12,.title ⟨3,.equalPair,3,2,6,0⟩ (.payable 6)) ∧
    old pair Integrated.journal 3=some (0,12,.gap .notSoleFull) ∧
    old pair Integrated.journal 4=some (0,12,.gap .notSoleFull) ∧
    old pair Integrated.strict 3=none ∧
    run pair=run single ∧ (claim pair 2).bind Ratio.integer=some 6 := by
  repeat' first | apply And.intro | rfl
end IntegratedCheck
end Dogma.Plural.Payout.Tests

namespace Dogma.Plural.Payout.Tests
theorem witnesses :
    Facts pair ∧ Facts two ∧ Facts divided ∧ Facts solo ∧
    ¬ Performance diverted ∧ ¬ Performance crossed := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (facts_iff ..).mp ((ordinary_iff pair (shares pair)).mp rfl).1
  · exact (facts_iff ..).mp ((ordinary_iff two (shares two)).mp rfl).1
  · exact (facts_iff ..).mp ((ordinary_iff divided (shares divided)).mp rfl).1
  · exact (facts_iff ..).mp ((ordinary_iff solo (shares solo)).mp rfl).1
  · have u : ledger diverted=some ⟨12,5,0,7⟩ := rfl
    intro h
    exact absurd (congrArg Ledger.used (Option.some.inj (u.symm.trans
      ((performance_iff ..).mpr h)))) (show (5:Nat)≠12 by decide)
  · have u : ledger crossed=some ⟨5,5,7,0⟩ := rfl
    intro h
    exact absurd (congrArg Ledger.byOthers (Option.some.inj (u.symm.trans
      ((performance_iff ..).mpr h)))) (show (7:Nat)≠0 by decide)
end Dogma.Plural.Payout.Tests
