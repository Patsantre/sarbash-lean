import Dogma.InjunctionSale
import Dogma.NegativeAgainTests
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
namespace Dogma.Injury.Restraint.Decision.Trials
open Redress.Fault.Trials (day)
open Again.Tests (x m previous money future)
def street (t : Shop.Terms) : Case :=
  ⟨Shop.restraint t,day t.first,day (t.last+1),.yes,(Shop.restraint t).answer,day 4,day 5⟩
def c := street Shop.terms
def alert : Signal :=
  ⟨41,Shop.restraint Shop.terms,⟨20,10,.abstain,.shop 4 7,1⟩,day 4,day 6,day 5,.yes,false,.yes⟩
def writ : Item Order := ⟨19,7,day 5,⟨c.title,day 4,⟨20,10,.abstain,.shop 4 7,1⟩⟩⟩
theorem atStreet :
    Shop.assessment ⟨Shop.terms,4,true,[]⟩=.stillRunning ∧
    basis c alert=.yes ∧
    decision .continuing c alert .yes=some writ.what ∧
    recorded c []=some [] ∧ recorded c [writ]=some [writ] ∧
    recorded c [writ,writ]=none ∧
    recorded c [{writ with deal:=17}]=some [] ∧
    recorded c [{writ with time:=day 4}]=some [] ∧
    recorded c [{writ with what:={writ.what with filed:=day 3}}]=some [] ∧
    recorded c [{writ with what:={writ.what with content:={c.claimed with against:=11}}}]=some [] := by decide
theorem sameClaim :
    wants c {alert with risk:=.unknown}=.unknown ∧
    wants c {alert with risk:=.no}=.no ∧
    wants c {alert with risk:=.conflict}=.conflict ∧
    wants c {alert with risk:=.no,occurred:=true}=.yes ∧
    wants c {alert with known:=⟨5,1⟩}=.unknown ∧
    wants c {alert with about:={alert.about with object:=.shop 5 7}}=.no ∧
    wants c {alert with belongs:={c.title with key:=7}}=.no ∧
    wants {c with compatible:=.no} alert=.no ∧
    wants {c with compatible:=.unknown} alert=.unknown ∧
    basis {c with claimed:={c.claimed with against:=11}} alert=.yes ∧
    wants {c with claimed:={c.claimed with against:=11}} alert=.no ∧
    wants {c with claimed:={c.claimed with object:=.shop 4 6}} alert=.no ∧
    ready .continuing c alert .unknown=.unknown ∧
    decision .continuing c alert .no=none := by decide

def sale : Again.Suit := {x with events:=[previous],filed:=⟨5,1⟩,heard:=⟨5,2⟩}
def late := {sale with heard:=day 7}
def act := model (titleOf sale)
theorem bothClaims :
    joint .holder .continuing .yes sale previous m=(some act,some ⟨0,2,0⟩) ∧
    joint .holder .continuing .yes sale previous {m with payments:=[money 1]}=(some act,some ⟨1,1,0⟩) ∧
    joint .holder .continuing .yes sale previous {m with payments:=[money 2]}=(some act,some ⟨2,0,0⟩) ∧
    joint .holder .continuing .yes sale previous {m with payments:=[money 2,money 2]}=(some act,none) ∧
    joint .holder .continuing .no sale previous m=(none,some ⟨0,2,0⟩) ∧
    joint .holder .continuing .yes late previous m=(none,some ⟨0,2,0⟩) ∧
    joint .holder .atFiling .yes late previous m=(some act,some ⟨0,2,0⟩) ∧
    joint .holder .atFiling .yes sale future m=(none,some ⟨0,2,0⟩) ∧
    joint .holder .atFiling .yes x future m=(some (model (titleOf x)),some ⟨0,2,0⟩) := by decide
end Dogma.Injury.Restraint.Decision.Trials
