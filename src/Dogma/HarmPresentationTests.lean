import Dogma.HarmPresentationReceipt
import Dogma.GuaranteeMainCases
import Dogma.HarmBeforeBoundary
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 22000
namespace Dogma.Guarantee.Harm.Before.Presentation.Examples
open Receipt (Posting claim)

def req (xs : List Call.Annexure) : Call.Request :=
  {Call.file with main:={Call.sheet with demand:=81, sent:=⟨2,2⟩, delivery:=.received ⟨2,3⟩, annexes:=xs}}
def mark : Review.Appearance :=
  {Review.old with demand:=81,form:=false,dated:=2,actual:=some false}
def packet : Packet :=
  ⟨Call.Bundle.Trial.send Call.prescribed,100,req [{Call.act with conforms:=some false}],
    [mark],⟨5,1⟩,.yes,.no⟩
def note : Pause.Letter := ⟨5,81,3,1,true,none,⟨3,1⟩,false⟩
def denial (p : Packet) : History := .denied p note
def expense : Expense :=
  { loss:=93, outlay:=⟨97,120,⟨4,1⟩,⟨4,2⟩,7⟩, currency:=1, who:=3, restores:=.yes,
    ordinary:=0, link:=⟨5,81,1,97,3,7,.no,.yes⟩ }
def empty : Packet := {packet with f:=req [],marks:=[],baseless:=.yes}
def loss : Expense :=
  {expense with who:=2,link:={expense.link with payer:=2,demandCause:=.yes,paperCause:=.no}}
def refund (n : Nat) (i := 201) (t := Moment.mk 4 4) (k := 93) (toWho := 2) : Posting :=
  ⟨i,5,t,⟨81,k,⟨97,1,toWho,.money 1,n,true⟩⟩⟩
def ask (xs : List Posting) (p := empty) (e := loss) :=
  claim p (some note) e xs .yes
def six := refund 6
def one := refund 1 202 ⟨4,5⟩

theorem demand :
    Before.run (denial empty) 0 [loss]=none ∧
    run (denial empty) 0 [loss]=some ⟨0,7,0⟩ ∧
    claim empty none loss [] .yes=some ⟨0,7,0⟩ ∧
    ask []=some ⟨0,7,0⟩ ∧ ask [six]=some ⟨0,1,0⟩ ∧
    ask [six,one]=some zero ∧ ask [refund 7]=some zero ∧
    ask [refund 8]=none ∧ ask [six,six]=none ∧ ask [one,six]=none ∧
    ask [refund 6 201 ⟨4,4⟩ 94]=some ⟨0,7,0⟩ ∧
    ask [refund 6 201 ⟨4,4⟩ 93 9]=some ⟨0,7,0⟩ ∧
    ask [refund 6 201 ⟨5,2⟩]=some ⟨0,7,0⟩ ∧
    ask [refund 6 201 ⟨4,1⟩]=some ⟨0,7,0⟩ ∧
    ask [{six with what:={six.what with refund:={six.what.refund with fromParty:=3}}}]=some ⟨0,7,0⟩ ∧
    ask [{six with what:={six.what with refund:={six.what.refund with received:=false}}}]=some ⟨0,7,0⟩ ∧
    ask [refund 6 97]=none ∧ ask [six] empty {loss with priorPrincipal:=1}=none := by
  repeat' first | apply And.intro | rfl

def unknown := {empty with f:={empty.f with main:={empty.f.main with inventoryKnown:=false}}}
theorem noInference :
    ask [] unknown=none ∧ ask [] {empty with marks:=[mark]}=none ∧
    ask [] {empty with baseless:=.no}=some zero ∧
    ask [] {empty with baseless:=.unknown}=none ∧ ask [] {empty with baseless:=.conflict}=none ∧
    ask [] empty {loss with link:={loss.link with demandCause:=.no}}=some zero ∧
    ask [] empty {loss with link:={loss.link with paperCause:=.yes}}=none ∧
    ask [] empty {loss with link:={loss.link with kind:=999}}=some ⟨0,7,0⟩ ∧
    claim empty (some note) loss [] .unknown=none ∧
    run (denial empty) 0 [loss,loss]=none ∧
    run (denial empty) 0 [loss,{loss with loss:=94}]=none := by
  repeat' first | apply And.intro | rfl

def twoCauses := {expense with link:={expense.link with demandCause:=.yes}}
def both := {packet with baseless:=.yes}
def shift : Item Main.Refund := ⟨98,5,⟨4,3⟩,⟨97,2,3,.money 1,3,true⟩⟩
def shared := {twoCauses with shift:=some shift}
theorem limit :
    ask [] packet expense=some ⟨7,0,0⟩ ∧
    ask [] both twoCauses=some ⟨7,0,0⟩ ∧
    ask [] both shared=some ⟨4,3,0⟩ ∧
    ask [refund 3,refund 4 202 ⟨4,5⟩ 93 3] both shared=some zero ∧
    ask [refund 3 201 ⟨4,2⟩] both shared=none ∧
    ask [refund 4] both shared=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Harm.Before.Presentation.Examples
