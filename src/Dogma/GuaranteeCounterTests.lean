import Dogma.GuaranteeCounterFile
import Dogma.GuaranteeAllKinds
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000
namespace Dogma.Guarantee.Autonomy.Counter.Trial
def sent : Intake.Dispatch := ⟨bank,bankDoc.presentation,Sent.send .dispatched 1,.prohibited,none⟩
def right : Cession.Right := ⟨⟨8,7,12,.agreement,1,2,.doAct,.money 1,20⟩,.ordinary,⟨⟨15,1⟩,none,none⟩⟩
def move : Cession.Move := ⟨17,7,8,1,2,3,⟨15,2⟩⟩
def letter : Item Offset.Statement := ⟨18,5,⟨16,1⟩,⟨3,1,8,5,20,some ⟨16,2⟩⟩⟩
def raw : File := ⟨sent,.prohibited,[],right,move,⟨2,3,true,true,20⟩,true,[],[],letter,⟨13,2⟩,1,100⟩
def sealed (x : File) := {x with marks:=[Issuance.sealed (paper x)]}
def origin := sealed raw
def direct := sealed {raw with terms:=.specified [8]}
def approve : Assent := ⟨move,1,⟨15,2⟩⟩
def agree := {origin with consents:=[approve]}
def later := {origin with agreements:=[grant]}
def cut : Moment := ⟨16,2⟩
def stayed : Option Offset.Bal := some ⟨100,20,0,0⟩
def offset : Option Offset.Bal := some ⟨80,0,0,20⟩
def check (x : File) := result .quoted x cut

theorem wording :
    check origin=stayed ∧ check agree=stayed ∧ result .explanation agree cut=offset ∧
    result .union agree cut=offset ∧ check direct=offset ∧
    result .explanation direct cut=stayed ∧ result .union direct cut=offset ∧
    check later=offset ∧ check (sealed {raw with terms:=.anyFromPrincipal})=offset ∧
    check (sealed {raw with terms:=.specified [7]})=stayed ∧
    check {origin with terms:=.specified [8]}=none := by
  repeat' first | apply And.intro | rfl

theorem delivery :
    result .quoted later ⟨16,1⟩=stayed ∧
    check {later with notice:={letter with what:={letter.what with received:=none}}}=stayed ∧
    check {later with agreements:=[{grant with effective:=⟨16,2⟩}]}=offset ∧
    check {later with agreements:=[{grant with effective:=⟨16,3⟩}]}=stayed ∧
    check {later with agreements:=[{grant with beneficiary:=2}]}=stayed ∧
    check {direct with notice:={letter with what:={letter.what with toParty:=2}}}=stayed ∧
    check {direct with notice:={letter with what:={letter.what with active:=9}}}=stayed ∧
    check {direct with notice:={letter with what:={letter.what with amount:=11}}}=some ⟨89,9,0,11⟩ := by
  repeat' first | apply And.intro | rfl

theorem title :
    check {direct with permitted:=false}=none ∧
    check {direct with pact:={direct.pact with willTake:=false}}=none ∧
    check {direct with move:={move with next:=4}}=none ∧
    check {direct with move:={move with id:=18}}=none ∧
    check {direct with own:={right with terms:={right.terms with due:=⟨16,3⟩}}}=stayed ∧
    check {direct with pact:={direct.pact with quantity:=12}}=some ⟨88,0,0,12⟩ ∧
    result .explanation {agree with consents:=[{approve with transfer:={move with id:=19}}]} cut=stayed ∧
    result .explanation {agree with consents:=[{approve with date:=⟨15,3⟩}]} cut=stayed := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Autonomy.Counter.Trial
