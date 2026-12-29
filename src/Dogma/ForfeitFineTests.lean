import Dogma.ForfeitFine
import Dogma.ForfeitBindingTests
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000
namespace Dogma.Forfeit.Law.File.Fine.Tests
open Redress.Fault.Trials (day yes no)
open Writing.Trials (sale office)
open Single (saleSheet selected)

def story (p : Nat) : Page :=
  {saleSheet with calendar:=⟨sale,day 4,[(⟨0,1⟩,⟨4,p⟩)],[]⟩}
def x := story 1
def sheet (a : Writing.Offer) :=
  {x with papers:={x.papers with draft:=some a}}
def answer (z : Page) := (options z).filterMap (decideOne z)
def prevented := {x with calendar:={x.calendar with
  barriers:=[⟨sale,⟨0,1⟩,day 4,day 5,true,false⟩]}}
def careful :=
  let f := x.incident.file
  {x with incident:={x.incident with file:={f with facts:={f.facts with inBusiness:=false}}}}

theorem edge :
    selected x=[] ∧ answer x=[.owed 5] ∧ answer (story 0)=[] ∧
    answer (story 17)=[.owed 5] ∧ answer {x with asOf:=day 4}=[] ∧
    answer {x with asOf:=⟨4,1⟩}=[.unresolved] ∧ answer prevented=[] ∧
    answer careful=[.excused] ∧
    answer {x with papers:={x.papers with untilDay:=some (day 4)}}=[] ∧
    answer {x with incident:={x.incident with base:=2}}=[] ∧
    answer {x with papers:={x.papers with active:=⟨4,1⟩}}=[] := by
  repeat' first | apply And.intro | rfl

theorem forms :
    answer (sheet {office with main:=.oral})=[.owed 5] ∧
    answer (sheet {office with main:=.notarial})=[.owed 5] ∧
    answer (sheet {office with form:=.notarial,separate:=false})=[.owed 5] ∧
    answer (sheet {office with form:=.exchange})=[.owed 5] ∧
    answer (sheet {office with separate:=false})=[] ∧
    answer (sheet {office with form:=.oral})=[] ∧
    answer (sheet {office with creditor:=⟨5,true⟩})=[] ∧
    answer (sheet {office with subject:=[(sale,.quality)]})=[] ∧
    answer (sheet {office with tariff:=⟨0,100,none⟩})=[] ∧
    answer {x with papers:={x.papers with draft:=none,law:=some ⟨sale,.delay,⟨7,0,none⟩,.yes⟩}}=[.owed 7] := by
  repeat' first | apply And.intro | rfl

end Dogma.Forfeit.Law.File.Fine.Tests
