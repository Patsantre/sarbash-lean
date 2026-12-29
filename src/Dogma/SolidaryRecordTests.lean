import Dogma.SolidaryDivision
import Dogma.LossSeveralTests
import Dogma.PluralPayout



set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 18000000
namespace Dogma.Plural.BurdenSeveral.Calibrated.Tests
open External.Schedule ShareBack Fraction Insolvent
open BurdenSeveral.Tests (move)
open Active.Trials (wire)


def rights : External.Case :=
  let c := Expense.Tests.tri 12
  let d := {c.atDebt.debt with holders := {agreed:=false}}
  {c with atDebt:={c.atDebt with debt:=d}, owners:=some ⟨7,17,.holders,[(20,5),(21,7)],.law,true⟩}
def one := move 2 12 1
def twice := move 5 11 2
def job (a b : Nat) (es : List Passive.Step) (who := 10) : Expense.Request :=
  ⟨External.Tests.hist rights [wire 61 20 a 10 1 10,wire 62 21 b 10 7 who],
    10,20,.yes,.yes,[],es⟩
def r := job 5 7 [one,twice]
def t : Moment := ⟨11,3⟩
def u : Moment := ⟨11,6⟩
def seen : Moment := ⟨11,8⟩
def history : Entry :=
  ⟨⟨money ⟨⟨10,[11,12]⟩,⟨20,[21]⟩,.borrowing⟩ 12,{agreed:=true}⟩,10,⟨10,9⟩,
   [⟨61,17,⟨10,1⟩,⟨7,.paid 10 20 (.money 1) 5⟩⟩,
    ⟨62,17,⟨10,7⟩,⟨7,.paid 10 21 (.money 1) 7⟩⟩,
    ⟨102,17,⟨11,2⟩,⟨7,.paid 12 10 (.money 1) 1⟩⟩],.yes,.ordinary⟩
def ledger : LossFinding.Ledger :=
  ⟨{history with steps:=history.steps ++ [⟨105,17,⟨11,5⟩,⟨7,.paid 11 10 (.money 1) 2⟩⟩]},
   u,⟨11,7⟩,.yes,.yes,.yes⟩
def notice : LossFinding.Notice := ⟨history,12,.recourse,t,⟨11,4⟩,.unpaid,.yes⟩
def docs : LossFinding.Sources := ⟨ledger,some notice,seen⟩
def att (v : LossFinding.Fact) := {docs with notice:=some {notice with fact:=v}}
def finalDocs := att .finalUnpaid
def query (b : Expense.Request) := Finding.request b 12 t u
def z : LossFinding.Division := ⟨⟨9,3⟩,⟨9,6⟩,⟨11,2⟩⟩

def cutOf (a : LossFinding.Request) : Entry :=
  let y := a.origin
  ⟨y.b,y.payer,y.t,Trace.snapshot y.steps y.b.file.deal a.point,y.expense,y.terms⟩
theorem cutOf_same (a) : cutOf a = LossFinding.prefixAt a := rfl
def correspond (b : Expense.Request) : LossFinding.Sources :=
  let a := Finding.request b 12 t u
  ⟨⟨a.origin,u,⟨11,7⟩,.yes,.yes,.yes⟩,
   some ⟨cutOf a,12,.recourse,t,⟨11,4⟩,.unpaid,.yes⟩,seen⟩
def letterCase (id : Nat) :=
  {r with x:={r.x with letters:=[External.Tests.letter 11 (some 5) .yes id 20]}}
def tick2 : Expense.Request :=
  {r with x:={r.x with c:={r.x.c with scale:=2}, cash:=[wire 61 20 10 10 1 10,wire 62 21 14 10 7 10]}}

def halfUnit := {Portions.Tests.request 7 7 false 10 7 2 with internal:=[one,twice]}
def report (b : Expense.Request) (ds : LossFinding.Sources) (k : Nat)
    (m := LossFinding.Reading.onDate) (scale := 1) (status := Evidence.yes) :=
  let s : Record := ⟨ds,k,scale,status⟩
  (divide m b 12 t u s,burden m b 12 t u s 10,claim m b 12 t u s 11)
def net (b : Expense.Request) (ticks : Nat) :=
  report b (correspond b) ticks
def thirds :=
  {r with x:={r.x with c:={r.x.c with scale:=3}, cash:=[wire 61 20 15 10 1 10,wire 62 21 21 10 7 10]}}

def ok := (some z,some (Ratio.mk 11 2),some (Ratio.mk 7 2))
def missing : Option LossFinding.Division × Option Ratio × Option Ratio := (none,none,none)

theorem distinctIds :
    Finding.claim .onDate (letterCase 102) 12 t u docs 11=some ⟨7,2⟩ ∧
    Finding.claim .onDate (letterCase 72) 12 t u docs 11=some ⟨7,2⟩ ∧
    report (letterCase 102) docs 1=missing ∧
    report (letterCase 102) finalDocs 1 .definitive=missing ∧
    report (letterCase 72) docs 1=ok ∧
    report (letterCase 72) finalDocs 1 .definitive=ok ∧
    net (letterCase 105) 1=missing ∧ net (letterCase 61) 1=missing ∧
    net (letterCase 106) 1=ok ∧ net (letterCase 107) 1=ok := by
  repeat' first | apply And.intro | rfl

theorem readings :
    report r docs 1 .onDate=ok ∧ report r docs 1 .definitive=missing ∧
    report r finalDocs 1 .onDate=ok ∧ report r finalDocs 1 .definitive=ok ∧
    report r {docs with notice:=none} 1 .onDate=missing ∧
    report r {docs with seen:=⟨11,6⟩} 1 .onDate=missing := by
  repeat' first | apply And.intro | rfl

theorem money :
    net r 1=ok ∧
    Finding.divide .onDate tick2 12 t u (correspond tick2)=none ∧
    net tick2 2=ok ∧ net thirds 3=ok ∧
    net tick2 1=missing ∧ net tick2 0=missing ∧ net thirds 2=missing ∧
    report tick2 docs 2=missing ∧ report tick2 (correspond tick2) 2 .onDate 2=missing ∧
    report tick2 (correspond tick2) 2 .onDate 1 .unknown=missing ∧
    report tick2 (correspond tick2) 2 .onDate 1 .no=missing := by
  repeat' first | apply And.intro | rfl

theorem halves :
    Payout.claim halfUnit 12=some ⟨7,3⟩ ∧
    net halfUnit 2=(some ⟨⟨4,3⟩,⟨4,6⟩,⟨6,2⟩⟩,some ⟨6,2⟩,some ⟨2,2⟩) ∧
    net halfUnit 1=missing ∧
    net {halfUnit with internal:=[move 2 12 2,twice]} 2=
      (some ⟨⟨1,3⟩,⟨1,6⟩,⟨5,2⟩⟩,some ⟨5,2⟩,some ⟨1,2⟩) ∧
    net {halfUnit with internal:=[move 2 12 3,twice]} 2=missing := by
  repeat' first | apply And.intro | rfl

theorem anyReading (m s j) :
    claim m (letterCase 102) 12 t u s j=none :=
  (clash (e:=one) (r:=letterCase 102) (List.mem_cons_self ..)
    (by change 102 ∈ [102,61,62];simp) m 12 t u s j).2.2

end Dogma.Plural.BurdenSeveral.Calibrated.Tests
