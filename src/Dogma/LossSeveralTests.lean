import Dogma.LossSeveralLink
import Dogma.BurdenPortionsTests


set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 22000000
namespace Dogma.Plural.BurdenSeveral.Finding.Examples
open External.Schedule ShareBack Fraction Insolvent
open LossFinding (Sources)
open BurdenSeveral.Tests (move)
open Portions.Tests (record)
def x := move 2 12 1
def y := move 4 11 2
def a := record (Portions.Tests.request 5 7 true) [x,y]
def startOnly := {a with endOf:={a.endOf with closing:={a.endOf.closing with kind:=.starting}}}
def fixedDocs (ks : List Person) (recipient : Person) : Sources :=
  let b : Passive.Debt :=
    ⟨money ⟨⟨10,[11,12]⟩,⟨20,ks⟩,.borrowing⟩ 12,{agreed:=true}⟩
  let before : Entry := ⟨b,10,⟨10,9⟩,
    [⟨201,17,⟨10,2⟩,⟨7,.paid 10 20 (.money 1) 5⟩⟩,
     ⟨202,17,⟨10,6⟩,⟨7,.paid 10 recipient (.money 1) 7⟩⟩,
     ⟨102,17,⟨11,2⟩,⟨7,.paid 12 10 (.money 1) 1⟩⟩],.yes,.ordinary⟩
  let after := {before with steps:=before.steps ++ [⟨104,17,⟨11,4⟩,⟨7,.paid 11 10 (.money 1) 2⟩⟩]}
  ⟨⟨after,⟨11,5⟩,⟨11,5⟩,.yes,.yes,.yes⟩,
    some ⟨before,12,.recourse,⟨11,3⟩,⟨11,4⟩,.finalUnpaid,.yes⟩,⟨11,5⟩⟩
def verifiedBoth := fixedDocs [21] 21
def verifiedSolo := fixedDocs [] 20

def z : LossFinding.Division := ⟨⟨9,3⟩,⟨9,6⟩,⟨11,2⟩⟩
def evidence (f : LossFinding.Fact) :=
  {verifiedBoth with notice:=verifiedBoth.notice.map fun (w : LossFinding.Notice) => {w with fact:=f}}
def assess (m : LossFinding.Reading) (r : Position) (s : Sources) :=
  divide m r 12 ⟨11,3⟩ ⟨11,5⟩ s

theorem replay :
    asked a = asked startOnly ∧
    Portions.due a.r 20 = 5 ∧ Portions.due a.r 21 = 7 ∧
    Portions.splitLoss a = some Portions.Tests.repaid12 ∧ Portions.splitLoss startOnly = none ∧
    LossFinding.divide .definitive (asked a) verifiedBoth = none ∧
    assess .definitive startOnly.r verifiedBoth = some z ∧
    assess .onDate a.r verifiedBoth = some z ∧
    burden .definitive a.r 12 ⟨11,3⟩ ⟨11,5⟩ verifiedBoth 10 = some ⟨11,2⟩ ∧
    burden .definitive a.r 12 ⟨11,3⟩ ⟨11,5⟩ verifiedBoth 11 = some ⟨11,2⟩ ∧
    claim .definitive a.r 12 ⟨11,3⟩ ⟨11,5⟩ verifiedBoth 10 = none ∧
    claim .definitive a.r 12 ⟨11,3⟩ ⟨11,5⟩ verifiedBoth 12 = none ∧
    claim .definitive a.r 12 ⟨11,3⟩ ⟨11,5⟩ verifiedBoth 11 = some ⟨7,2⟩ := by
  repeat' first | apply And.intro | rfl

theorem different :
    assess .definitive a.r (evidence .unpaid) = none ∧
    assess .onDate a.r (evidence .unpaid) = some z ∧
    assess .definitive a.r (evidence .delay) = none ∧
    assess .onDate a.r (evidence .delay) = none ∧
    assess .onDate a.r (evidence .silence) = none ∧
    assess .onDate a.r {verifiedBoth with notice:=none} = none ∧
    assess .onDate a.r {verifiedBoth with notice:=verifiedSolo.notice} = none ∧
    assess .onDate a.r {verifiedBoth with ledger:=verifiedSolo.ledger} = none := by
  repeat' first | apply And.intro | rfl


def refresh (r : Position) :=
  let h := request r 12 ⟨11,3⟩ ⟨11,5⟩
  {verifiedBoth with ledger:={verifiedBoth.ledger with record:=h.origin}, notice:=verifiedBoth.notice.map fun (w : LossFinding.Notice) => {w with history:={h.origin with steps:=h.origin.steps.filter fun e => e.time.through h.point}}}
def miss := (record (Portions.Tests.request 6 6 true) [x,y]).r
def several := (record (Portions.Tests.request 5 7 true 11) [x,y]).r
def again := {a.r with internal:=[x,x,y]}
def late := {a.r with internal:=[x,move 4 12 1]}
def terms := {a.r with signatures:=Expense.Tests.sign Expense.Tests.early}
def askedAgain (r : Position) := assess .definitive r (refresh r)

theorem limits :
    refresh a.r = verifiedBoth ∧ askedAgain a.r = some z ∧
    askedAgain miss = none ∧ askedAgain several = none ∧ askedAgain again = none ∧
    askedAgain terms = none ∧ LossFinding.confirmed .definitive
      (request late 12 ⟨11,3⟩ ⟨11,5⟩) (refresh late) = true ∧
    LossFinding.verified (request late 12 ⟨11,3⟩ ⟨11,5⟩) (refresh late) = true ∧
    askedAgain late = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Plural.BurdenSeveral.Finding.Examples
