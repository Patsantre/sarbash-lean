import Dogma.LinkedBasis
import Dogma.BatchCases
set_option autoImplicit false
namespace Dogma.ExchangeTime.Linked.Quantity.Tests
open Linked.Tests
def cash := [remit 33 3 1 1,remit 12 4 1 2]
def sale := withTape (buy 45) cash
def atSix (n : Nat) (r : Bool) : Quality.Event :=
  let e := item 6
  {e with act:={e.act with time:=⟨6,3⟩,what:={e.act.what with units:=n}},received:=r}
def bought (m : Nat) := withTape sale (cash++[{(atSix m true).act with uid:=9}])
def choice (m n : Nat) (w : Way) :=
  (assess sale (atSix m true) DefaultTime.base.places .received .with328 .explanation
    .cooperation w n harm).map Findings.available
def afterward (m n : Nat) :=
  (showAt (bought m) ⟨7,1⟩ .waiting n).map Findings.available
def call : Item DemandTime.Call := ⟨11,2,⟨2,0⟩,⟨7,20,10,some ⟨11,1⟩⟩⟩
def called := {sale with x:={sale.x with calls:=[call]}}
def atTen : Quality.Event :=
  let e := item 10
  {e with act:={e.act with time:=⟨10,3⟩}}
open Exchange.Batch
def contract : Order :=
  {Trials.sale 100 1 .advance with
    cash:=sale.x.advance.claim
    supply:=⟨sale.x.principal,true,false,false,[⟨.terms,8,none,none⟩]⟩
    due:=⟨5,9⟩}
def application (m n : Nat) :=
  sue .accepted contract {} (accepted sale (atSix m true)) ⟨6,3⟩ {} (priceClaim contract n) none

theorem remaining :
    choice 100 55 .decline=some false ∧ choice 100 55 .stop=some false ∧
    afterward 100 55=some false ∧ afterward 100 1=some false ∧
    choice 60 40 .stop=some true ∧ choice 60 41 .stop=some false ∧
    afterward 60 40=some true ∧ afterward 60 41=some false ∧
    choice 20 55 .decline=some true ∧ choice 20 56 .decline=some false ∧
    (Quality.count ⟨sale.x.principal,⟨6,3⟩,[]⟩ (atSix 100 true) ⟨6,3⟩).openAmount=0 := by
  repeat' first | apply And.intro | rfl

theorem price :
    application 100 55=some .pass ∧ application 100 56=some .amount ∧
    application 60 15=some .pass ∧ application 60 16=some .insufficient ∧
    sue .accepted contract {} (accepted sale (atSix 100 false)) ⟨6,3⟩ {}
      (priceClaim contract 55) none≠some .pass ∧
    assess sale (atSix 100 true) DefaultTime.base.places .received .with328 .explanation
      .cooperation .decline 55 harm=some ⟨some ⟨5,9⟩,some (true,false),false,true⟩ := by decide

def tested (f : Contract) (c : CountFrom) :=
  (compareAt c f atTen DefaultTime.base.places .waiting .with328 .cooperation .decline 55 harm).map
    (fun x => (x.available,x.losses))

def fixed := {called with x:={called.x with agreedLast:=some 8}}

theorem whenDue :
    datesFor .reasonable (snapshot called atTen.act.time)=[5] ∧
    datesFor (.demand .presentation) (snapshot called atTen.act.time)=[9] ∧
    datesFor (.demand .receipt) (snapshot called atTen.act.time)=[] ∧
    datesFor (.demand .receipt) (snapshot called ⟨11,1⟩)=[18] ∧
    tested called .reasonable=some (true,true) ∧
    tested called (.demand .presentation)=some (true,true) ∧
    tested called (.demand .receipt)=some (false,false) ∧
    tested fixed (.demand .receipt)=some (true,true) ∧
    tested fixed (.demand .presentation)=some (true,true) := by
  repeat' first | apply And.intro | rfl
end Dogma.ExchangeTime.Linked.Quantity.Tests
