import Dogma.PairReport
import Dogma.CommonTrials
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000
namespace Dogma.Repeat.Common.Pair.Trials
open Dogma.Pilot Revision Revision.Integrated Revision.Integrated.Tests Revision.Comparison Life Life.Ledger Mixed

def history (n : Nat) (rs : List Event) (ms : List Model.Recourse) :=
  let xs := [tick 1 .opened,tick 2 (.security 2 n false),tick 3 (.paid 2 1 2 n)]++rs
  let st := oneDay [] ms
  let inp := {st with raw:={st.raw with terms:={st.raw.terms with principal:=n},events:=xs}}
  recorded ⟨inp,early {refund:=some true,surety:=some true},{}⟩

def owing := [tick 4 (.paid 4 1 2 1),tick 5 (.paid 4 1 2 1)]
def twoCosts := history 2 (owing ++ [tick 6 (.paid 1 4 2 1),tick 7 (.paid 2 4 2 1)])
  [⟨6,4,.refund⟩,⟨7,5,.repeatRegress⟩]
def twoDirect := history 2 (owing ++ [tick 6 (.paid 1 4 2 1),tick 7 (.paid 1 4 2 1)])
  [⟨6,4,.refund⟩,⟨7,5,.refund⟩]
def route : Case := ⟨3,.absent,⟨4,.yes,false⟩,⟨5,.yes,false⟩,⟨context,.recorded,.receipt1238⟩,.each⟩

def view (a : History) := (a.e.claim.source,a.actual.payments,a.actual.paid)
def readBoth (i : Integrated.Request) (f : Case) (v : Policy := strict) :=
  (examine i v f).map fun d =>
    (view d.a,view d.b,d.both.map fun t => (t.1.result,t.2.result))
def conclusion (i : Integrated.Request) (f : Case) (v : Policy := strict) :=
  (readBoth i f v).map fun p => p.2.2

def excess := history 2 (owing ++ [tick 6 (.paid 1 4 2 2)]) [⟨6,4,.refund⟩]
def doubled := history 2 (owing ++ [tick 6 (.paid 1 4 2 1)]) [⟨6,4,.refund⟩,⟨6,5,.refund⟩]
def split (first second : Person) (x y : Path) (n : Nat := 1) :=
  history 2 [tick 4 (.paid 4 1 2 2),tick 5 (.paid first 4 2 1),tick 6 (.paid second 4 2 n)]
  [⟨5,4,x⟩,⟨6,4,y⟩]
def problem (i : Integrated.Request) :=
  match Integrated.evaluate i strict with
  | .error (.history e) => some e
  | _ => none

def back (j i n : Nat) := {twoCosts with payouts:=[⟨8,17,1,8,j,i,1,2,n⟩]}
def laterPay := history 2 [tick 4 (.paid 4 1 2 1),tick 8 (.paid 4 1 2 1),
  tick 9 (.paid 1 4 2 1),tick 10 (.paid 2 4 2 1)] [⟨9,4,.refund⟩,⟨10,8,.repeatRegress⟩]
def learn (a b : Bool) := {twoCosts with base:={twoCosts.base with
  awareness:=fun j => some ⟨1,0,⟨some false,some (if j=4 then a else b)⟩⟩}}
def useMail : Case := {route with
  second:={route.second with source:=8}
  letter:=.posted ⟨1,6⟩ true
  plan:={route.plan with notice:=Common.Tests.mailing}}

def bothDue := some ((4,[Model.Recourse.mk 6 4 .refund],1),
    (5,[Model.Recourse.mk 7 5 .repeatRegress],1),[(Outcome.refund,Outcome.due 2 1 1 1)])

theorem paired :
    readBoth twoCosts route=bothDue ∧ readBoth twoCosts route journal=bothDue ∧
    readBoth twoCosts {route with unit:=.together}=
      some ((4,[⟨6,4,.refund⟩],1),(5,[⟨7,5,.repeatRegress⟩],1),[]) ∧
    conclusion twoDirect route=some [(.refund,.refund)] ∧
    conclusion twoDirect {route with unit:=.together}=some [(.refund,.refund)] ∧
    conclusion twoCosts {route with second:=route.first}=none ∧
    conclusion twoCosts {route with first:=route.second,second:=route.first}=none := by
  repeat' first | apply And.intro | rfl

theorem stopped :
    problem excess=some (.primary (.recovery 6 (.aboveLimit 1))) ∧
    problem doubled=some (.primary (.recovery 6 .wrongMark)) ∧
    problem (split 1 2 .refund .repeatRegress)=some (.primary (.recovery 6 .incompatible)) ∧
    problem (split 2 1 .repeatRegress .refund)=some (.primary (.recovery 6 .incompatible)) ∧
    problem (split 1 1 .refund .refund 2)=some (.primary (.recovery 6 (.aboveLimit 1))) ∧
    Common.Tests.answers (split 1 1 .refund .refund) quiet context=some [.refund] := by
  repeat' first | apply And.intro | rfl

theorem afterRefund :
    conclusion (back 5 7 1) route=some [(.refund,.due 2 1 1 0)] ∧
    problem (back 4 7 1)=some (.payment ⟨8,4,.noReceipt⟩) ∧
    problem (back 5 6 1)=some (.payment ⟨8,5,.wrongReceipt⟩) ∧
    problem (back 5 7 2)=some (.payment ⟨8,5,.aboveLimit 1⟩) := by
  repeat' first | apply And.intro | rfl

theorem oneMessage :
    conclusion laterPay useMail=some [] ∧
    conclusion laterPay {useMail with plan:=route.plan}=some [(.refund,.due 2 1 1 1)] ∧
    conclusion twoCosts {route with letter:=.posted ⟨1,4⟩ true}=some [] ∧
    Common.Tests.answers (learn true false) quiet context=some [.refund] ∧
    Common.Tests.answers (learn true false) {quiet with source:=5} context=some [.due 2 1 1 1] ∧
    conclusion (learn true false) route=some [] := by
  repeat' first | apply And.intro | rfl

end Dogma.Repeat.Common.Pair.Trials
