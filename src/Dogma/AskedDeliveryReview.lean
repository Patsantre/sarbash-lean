import Dogma.AskedDeliveryTests
import Dogma.OrderMissedTests




set_option autoImplicit false
namespace Dogma.AskedDelivery
open Redress.Actors.Work (Job)

namespace Review
open Redress.Actors
open Redress.Actors.Work
open Redress.Actors.Work.Missed
open Redress.Actors.Work.Missed.Tests (late offerAt first second)
open Redress.Actors.Dated (appointment proof harm)
open Dogma.AskedDelivery.Tests (ordinary due mandate one other full record latePiece)

def portion (n : Nat) : Job :=
  let x := offerAt due
  let e := x.frame.proposal
  {x with defect := false, frame := {x.frame with
    proposal := {e with what := {e.what with units := n}}}}

def oldMandate : Mandate :=
  ⟨late.frame.principal,late.due,{Actor.instruction true false with time := ⟨7,1⟩}⟩

def onWork (n : Nat) :=
  fromJob (portion n) oldMandate [] true
    ⟨oldMandate,[(portion n).frame.proposal],appointment,ordinary,.no⟩ .context

theorem D2387 :
    given (portion 99) = true ∧ (portion 99).frame.same = true ∧
    onTime (portion 99) = true ∧ decideCase (portion 99) .context = .outside ∧
    review (portion 99) true appointment (first 10) = none ∧
    review (portion 100) true appointment (first 10) = none ∧
    onWork 99 = some ⟨⟨⟨99,1,0⟩,⟨99,1,0⟩,false⟩,.party 10⟩ ∧
    onWork 100 = some ⟨⟨⟨100,0,0⟩,⟨100,0,0⟩,false⟩,.absent⟩ := by
  repeat' first | apply And.intro | rfl

def losses (c : Evidence) :=
  (pair late .context true {appointment with caused := c} (first 10) (second 10) .yes).map
    fun z => (z.1.debtor,z.1.units,z.2.debtor,z.2.units)

theorem D2387_cause :
    losses .yes = some (10,40,10,15) ∧ losses .unknown = none ∧
    (recover late .context (second 10).file (second 10).loss 10).map Bond.units = some 15 := by
  exact ⟨rfl,rfl,rfl⟩

def shipment (obj n : Nat) : Job :=
  let fr := Actor.forDebtor (.thing 61) 30 8 n
  let data := {fr.proposal.what with object := .thing obj}
  let delivery := {fr.proposal with time := due, what := data}
  {late with frame := {fr with directions := [Actor.instruction true false], proposal := delivery}}

def complaint (x : Job) (p : Person) :=
  let c := fact x false
  (recover x .context (proof c (.quality .context) p) (harm c) p).map
    fun b => (b.source,b.deal,b.debtor,b.creditor,b.units)

theorem D2390_old (a : Dossier) (l : Redress.Loss) (p : Person) (claim : Plea)
    (e : Defects.Link) (v : Defects.Reading) :
    given (shipment 62 100) = true ∧ onTime (shipment 62 100) = true ∧
    (shipment 62 100).defect = true ∧ (shipment 62 100).frame.same = false ∧
    recover (shipment 62 100) v a l p = none ∧
    review (shipment 62 100) true e claim = none := by
  repeat' first | apply And.intro | rfl

def inspect (j : Job) (a : File) (more : List (Item Delivery) := []) :=
  (fromJob j mandate more true a .context).map fun x =>
    (x.figures.kind,x.figures.initial.openAmount,x.figures.current.openAmount,x.liable)



theorem D2390 :
    complaint (shipment 62 100) 10 = none ∧
    complaint (shipment 61 100) 10 = some (7,17,10,20,40) ∧
    complaint {shipment 61 100 with law := .yes} 30 = some (7,17,30,20,40) ∧
    inspect (shipment 62 100) other = some (.wrong,100,100,.party 10) ∧
    inspect {shipment 62 100 with defect := false} other = some (.wrong,100,100,.party 10) ∧
    inspect (shipment 61 100) (record [full]) = some (.covered,0,0,.absent) ∧
    inspect {shipment 61 99 with defect := false} one = some (.short,1,1,.party 10) ∧
    inspect {shipment 61 99 with defect := false} one [latePiece] = some (.short,1,0,.party 10) := by
  repeat' first | apply And.intro | rfl

end Review
end Dogma.AskedDelivery
