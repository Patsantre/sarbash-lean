import Dogma.GuaranteePayClock
import Dogma.GuaranteePrincipalTests
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace Dogma.Guarantee.Review.Parcel.Trial
open Principal.Example (batch more)
def x : File := ⟨bank,Call.prescribed,batch,none,{},.yes⟩
def t : Moment := ⟨20,5⟩
def p : Decision := ⟨5,8,3,⟨19,1⟩,true⟩
def part := Ledger.money 17 19 2 8 40
def rest := Ledger.money 18 20 1 8 60
def trial (xs : Ledger.History) (v := Clock.common) (d := p) (cut := t) :=
  assess x cut d xs .received .different v
def ordinary := Dates.mk 15 19
def fromLetter := Dates.mk 12 16
def plus (l : Call.Letter) := {x with f:={batch with additions:=[l]}}
def view (y : File) (b := Bundle.received) (r := Span.different) (cut := t) :=
  interval y cut b r

theorem calendar :
    view x=some ordinary ∧ view {x with closed:=.unknown}=none ∧
    view x .received .different ⟨14,0⟩=none ∧
    view (plus {more with fromParty:=4})=none ∧
    view (plus {more with accompaniesRequest:=some false})=some fromLetter ∧
    view (plus {more with accompaniesRequest:=none})=none ∧
    view (plus {more with annexes:=[]})=some fromLetter ∧
    view {x with f:=Call.file}=some fromLetter ∧ view {x with f:=Call.file} .required=none ∧
    view {x with calendar:={closedDays:=[19,20]}}=some ⟨15,21⟩ ∧
    view {x with clause:=some 1}=some ⟨15,15⟩ ∧
    view {x with clause:=some 1} .received .increase=none ∧
    view {x with clause:=some 30} .received .increase=some ⟨15,44⟩ ∧
    view {x with clause:=some 31}=none := by
  repeat' first | apply And.intro | rfl

theorem days :
    trial [part,rest]=some (ordinary,true,some 100,100,.delay) ∧
    trial [part,rest] .reviewOnly=some (ordinary,true,some 100,100,.noDate) ∧
    trial [part,rest] .common p ⟨19,3⟩=some (ordinary,true,some 100,40,.openPeriod) ∧
    trial [part,{rest with time:=⟨19,3⟩}]=some (ordinary,true,some 100,100,.paidInTime) ∧
    trial [part,{rest with what:={rest.what with beneficiary:=4}}]=some (ordinary,true,some 100,40,.delay) ∧
    trial []=some (ordinary,true,some 100,0,.delay) ∧
    trial [] .common {p with positive:=false}=some (ordinary,true,none,0,.noDecisionToPay) ∧
    trial [] .common {p with made:=⟨20,1⟩}=some (ordinary,false,some 100,0,.delay) ∧
    trial [] .common {p with made:=⟨14,0⟩}=none ∧
    trial [] .common {p with demand:=7}=none ∧
    trial [part,part]=none ∧ trial [{part with time:=⟨19,0⟩}]=none ∧
    trial [{part with time:=⟨19,1⟩}]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Review.Parcel.Trial
