import Dogma.SecondaryBatchChoice
import Dogma.SecondaryNoticeTests
set_option autoImplicit false
set_option maxHeartbeats 7500000
namespace Dogma.Secondary.Triangle.Batch.Tests
open Triangle.Tests (full priorForty paidMain cash money)
open Notice.Tests (notified without warn)

def goods : Bond := ⟨14,17,1,.agreement,1,2,.doAct,.thing 91,10⟩
def lot : Lot :=
  ⟨goods,91,1,⟨60,17,⟨1,2⟩,⟨14,1,2,.thing 91,10⟩⟩,
    ⟨61,17,⟨7,3⟩,⟨60,7,.yes,.yes,200,140⟩⟩,70⟩
def finding (m : Finding) := {lot with report:={lot.report with what:=m}}
def letter (number pos addressee against : Nat) : Statement :=
  ⟨number,17,⟨9,pos⟩,⟨2,addressee,against,61,70,.yes⟩⟩
def ask := letter 62 1 1 8
def forwarded := letter 63 3 3 62
def informed : Notice.File := {notified with letters:=[warn 0]}
def packet : Response := ⟨ask,forwarded⟩
def projected : Plan := ⟨full.x,⟨9,5⟩,[],informed,.yes⟩
def terms (a := informed) (u := ask) (v := forwarded) (d := lot) :=
  quote {projected with file:=a} d ⟨u,v⟩

theorem price :
    certified full.x lot=true ∧ certified full.x {lot with lower:=69}=false ∧
    certified full.x {lot with lower:=71}=false ∧
    certified full.x {lot with goods:={goods with source:=9}}=false ∧
    certified full.x {lot with goods:={goods with units:=11}}=false ∧
    certified full.x {lot with supply:={lot.supply with what:={lot.supply.what with recipient:=3}}}=false ∧
    certified full.x (finding {lot.report.what with received:=141})=false ∧
    certified full.x (finding {lot.report.what with priceKey:=3})=false ∧
    certified full.x (finding {lot.report.what with supply:=59})=false ∧
    certified full.x (finding {lot.report.what with defectiveOnReceipt:=.no})=false ∧
    certified full.x (finding {lot.report.what with defenceAtCall:=.unknown})=false := by
  repeat' first | apply And.intro | rfl

theorem chainOfEvents :
    terms=some ⟨0,100,70,30⟩ ∧ terms without=none ∧ terms notified=none ∧
    terms {informed with complete:=.unknown}=none ∧
    terms {informed with letters:=[{warn 0 with uid:=60}]}=none ∧
    terms informed (letter 62 1 3 8)=none ∧ terms informed (letter 62 1 1 9)=none ∧
    terms informed {ask with what:={ask.what with sender:=3}}=none ∧
    terms informed {ask with what:={ask.what with effective:=.unknown}}=none ∧
    terms informed {ask with what:={ask.what with report:=60}}=none ∧
    terms informed ask (letter 63 3 1 62)=none ∧ terms informed ask (letter 63 3 3 8)=none ∧
    terms informed ask (letter 63 5 3 62)=none ∧ terms informed ask (letter 63 6 3 62)=none ∧
    terms informed ask (letter 62 4 3 62)=none ∧
    terms informed ask {forwarded with what:={forwarded.what with lower:=80}}=none ∧
    terms informed ask forwarded {lot with report:={lot.report with time:=⟨9,2⟩}}=none := by
  repeat' first | apply And.intro | rfl

def after (p : Payment) := checkPay p informed lot packet
def allPaid := {priorForty with before:=[paidMain 30]}

theorem sameHistory :
    after full=some (⟨0,100,70,30⟩,⟨70,0,0,100,70,0,30⟩) ∧
    after (resized full 70)=some (⟨0,100,70,30⟩,⟨70,0,0,70,70,0,0⟩) ∧
    quote (planAt priorForty informed) lot packet=some ⟨55,45,15,30⟩ ∧
    after priorForty=some (⟨55,45,15,30⟩,⟨70,40,15,60,15,0,45⟩) ∧
    after (resized priorForty 45)=some (⟨55,45,15,30⟩,⟨70,40,15,45,15,0,30⟩) ∧
    after (resized priorForty 15)=some (⟨55,45,15,30⟩,⟨70,40,15,15,15,0,0⟩) ∧
    after (resized priorForty 10)=some (⟨55,45,15,30⟩,⟨70,40,15,10,10,5,0⟩) ∧
    quote (planAt allPaid informed) lot packet=some ⟨70,30,0,30⟩ ∧
    after (resized allPaid 0)=none ∧
    after {priorForty with actual:=cash 63 3 60 9 5}=none ∧
    after {priorForty with actual:=cash 42 2 60 9 5}=none ∧
    after {priorForty with before:=[cash 34 2 15 9 1]}=none ∧
    after {priorForty with before:=[cash 60 2 15 9 2]}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.Triangle.Batch.Tests
