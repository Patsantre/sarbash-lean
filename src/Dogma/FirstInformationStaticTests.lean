import Dogma.FirstInformationStatic
import Dogma.FirstInformationTests
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000

namespace Dogma.Guarantee.End.Accord.Closing.Knowledge.FirstInformation.Static.Tests
open Knowledge.Trial (period)
open Accord.Trials (pact)
def t (i : Nat) : Moment := ⟨21,i⟩
def sum : Price := .add (.fixed 64) (.fixed 36)
def mark : Observation := ⟨5,3,t 3,.yes,.expiry⟩
def mail : Post := ⟨5,3,2,t 4,some (t 6),true,.expiry⟩
def paper (q : Price) : Accord.Case :=
  let s := {Accord.Trials.s with text:={bank with quantity:=q}}
  let x := {Accord.Trials.draft false with dispatch:=s,requests:=[],cut:=t 9}
  {x with marks:=[⟨page x,3,.law,true⟩]}
def file (q : Price) : Docket := ⟨⟨paper q,none,none⟩,[mark],[],.yes⟩
def go (d : Docket) (v := View.arrival) := inspect .term d v period
def due (a : Performance) : Result := ⟨.duty (t 3),some (t 5),some a⟩
def unshown : Result := ⟨.notShown,none,none⟩

theorem expiry (r : Reading) (v : View) :
    FirstInformation.inspect r (file sum) v period=none ∧
    inspect r (file fixed) v period=some [due .missed] ∧
    inspect r (file sum) v period=some [due .missed] ∧
    inspect r (file (.add fixed (.subtract (.observed 9) (.observed 9)))) v period=
      some [due .missed] := by
  cases r <;> cases v <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem notInterchangeable :
    go {file sum with file:={ (file sum).file with source:=
      {paper sum with marks:=(paper fixed).marks}}}=none ∧
    go {file sum with file:={ (file sum).file with source:=
      {paper sum with limit:=99}}}=none ∧
    go (file (.observed 9))=none ∧ go (file (.fromDay 16 fixed (.fixed 101)))=none ∧
    go {file sum with complete:=.unknown}=none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem knowledge :
    go {file sum with records:=[{mark with atTime:=⟨20,99⟩}]}=some [unshown] ∧
    go {file sum with records:=[{mark with byWhom:=2}]}=some [unshown] ∧
    go {file sum with records:=[{mark with reason:=.payment}]}=some [unshown] ∧
    go {file sum with records:=[{mark with learned:=.unknown}]}=some [unshown,due .missed] ∧
    go {file sum with records:=[{mark with learned:=.conflict}]}=some [] ∧
    go {file sum with letters:=[mail]} .dispatch=some [due .onTime] ∧
    go {file sum with letters:=[mail]} .arrival=some [due .late] ∧
    go {file sum with letters:=[{mail with recipient:=1}]} .dispatch=some [due .missed] := by
  repeat' first | apply And.intro | rfl

def release (d : Deal) : Docket :=
  ⟨⟨{paper sum with cut:=⟨15,9⟩,assent:=some d},none,none⟩,
    [⟨5,3,⟨14,3⟩,.yes,.will⟩],[],.yes⟩
theorem texts :
    go (release pact)=some [⟨.duty ⟨14,3⟩,some ⟨14,5⟩,some .missed⟩] ∧
    go (release {pact with wording:={pact.wording with acceptance:=
      {End.reply with text:=7}}})=some [⟨.stillOpen,none,none⟩] := by
  exact ⟨rfl,rfl⟩
end Dogma.Guarantee.End.Accord.Closing.Knowledge.FirstInformation.Static.Tests
