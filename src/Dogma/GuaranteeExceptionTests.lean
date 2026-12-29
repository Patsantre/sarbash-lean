import Dogma.GuaranteeOwnViolation
import Dogma.GuaranteeExchangeFacts
import Dogma.GuaranteeCostTests
import Dogma.GuaranteeRelianceTests
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
namespace Dogma.Guarantee.Recourse.Inside.Trial
open Guarantee.Call (file amended prescribed)
open Guarantee.Cost.Trials (usual coveredByBank)
def doc := Reliance.Trial.make {Reliance.Trial.sent with filing:=prescribed}
def permission : Grant := ⟨written,8,1,.money 1,100,⟨14,2⟩,.yes⟩
def late := {permission with permit:={written with given:=⟨14,3⟩}}
def agreed := {permission with permit:={written with source:=.agreement}}
def x : File := ⟨doc,100,usual,file,[],Recourse.order,[],time,.yes⟩
def y := {x with grants:=[permission]}
def z := {x with request:=amended,stamps:=[Review.old,Unified.eight]}
def check (gs : List Grant) (u := Approach.internal) := report {x with grants:=gs} u
def denied := some (false,false,0)
def allowed := some (false,false,100)
def outside := some (false,true,100)
def work : Bond := ⟨12,7,7,.agreement,1,2,.doAct,.thing 9,4⟩
def e := Exchange.sent work 4 40 ⟨9,0⟩
def sale : Business := ⟨⟨work,builder,true⟩,[e],Guarantee.order,.yes,.yes⟩
def advance := Exchange.sent builder 18 41 ⟨9,1⟩

theorem economic :
    scenario x sale .internal=(some 100,denied) ∧ scenario y sale .internal=(some 100,allowed) ∧
    scenario y {sale with history:=[e,advance]} .internal=(some 82,allowed) ∧
    scenario y {sale with history:=[{e with what:={e.what with units:=3}}]} .internal=(none,allowed) ∧
    scenario y {sale with history:=[{e with time:=⟨9,2⟩}]} .internal=(none,allowed) ∧
    scenario y {sale with pair:={sale.pair with interlocked:=false}} .internal=(none,allowed) ∧
    scenario y {sale with order:={sale.order with byWhom:=8}} .internal=(none,allowed) ∧
    scenario y {sale with history:=[{e with what:={e.what with recipient:=3}}]} .internal=(none,allowed) := by
  repeat' first | apply And.intro | rfl

theorem interests :
    report z .internal=some (true,true,100) ∧
    report {z with issuance:=coveredByBank} .internal=some (true,true,0) ∧
    report {z with stamps:=[Review.old]} .internal=none ∧
    report {y with complete:=.unknown} .internal=none ∧
    report {y with paid:={y.paid with what:={y.paid.what with received:=false}}} .internal=none ∧
    report {y with paid:={y.paid with time:=⟨11,1⟩}} .internal=none ∧
    report {y with issuance:={usual with obligor:=3}} .internal=none ∧
    check [permission] .atPayment=outside ∧ check [late] .atPayment=allowed ∧
    check [late] .both=outside ∧ check [late] .internal=allowed ∧
    check [agreed] .both=allowed ∧ check [{late with permit:={late.permit with source:=.agreement}}]=denied := by
  repeat' first | apply And.intro | rfl

theorem exact :
    check [{permission with permit:={written with principal:=1}}]=denied ∧
    check [{permission with permit:={written with payment:=88}}]=denied ∧
    check [{permission with effective:=.unknown}]=none ∧
    check [{permission with effective:=.no}]=denied ∧
    check [{permission with demand:=9}]=denied ∧ check [{permission with named:=3}]=denied ∧
    check [{permission with amount:=99}]=denied ∧ check [{permission with asset:=.money 2}]=denied ∧
    check [{permission with whenPaid:=⟨14,3⟩}]=denied ∧
    check [{permission with permit:={written with given:=⟨16,2⟩}}]=denied ∧
    check [permission,agreed,permission]=allowed ∧
    check [{permission with permit:={written with amount:=40}},
      {agreed with permit:={agreed.permit with amount:=55}}]=some (false,false,55) := by
  repeat' first | apply And.intro | rfl

def c : Extra := ⟨sanction,8,⟨13,1⟩,3,5,.yes⟩
def exc : Grant := ⟨express,8,1,.money 1,5,⟨15,1⟩,.yes⟩
def pact := {exc with permit:={express with source:=.agreement,given:=⟨12,2⟩}}
def run (gs : List Grant) (s := ExceptionScope.separate) (a := c) :=
  together {z with grants:=gs} a .internal s
theorem own :
    run []=some (100,0) ∧ run [permission] .common=some (100,0) ∧
    run [exc] .separate=some (100,0) ∧ run [exc] .common=some (100,5) ∧
    run [pact] .separate=some (100,5) ∧ run [pact,exc,pact] .common=some (100,5) ∧
    run [pact] .common {c with responsible:=2}=none ∧ run [pact] .common {c with own:=.unknown}=none ∧
    run [pact] .common {c with paid:={sanction with uid:=1}}=none ∧
    run [pact] .common {c with paid:={sanction with what:={sanction.what with received:=false}}}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Recourse.Inside.Trial
