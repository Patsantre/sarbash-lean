import Dogma.GuaranteeSoleTests
import Dogma.SuretyRoute
set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 15000
namespace Dogma.Guarantee.Issuance.Sole.Accessory
open Dogma.Personal.Routes




structure Sale where
  file : File
  main : Bond
  request : Order
  due : Moment
  cash : List (Item Delivery)

def valid (x : Sale) :=
  let d := x.file.step.text
  issue .applicant d x.main x.request && moneyFor x.main.object d.object &&
  x.main.conduct==Mode.doAct && decide (0<x.main.units) &&
  x.due.through x.file.day && Trace.ordered x.cash &&
  x.cash.all (fun e => e.time.through x.file.day)
def result (x : Sale) :=
  if valid x then
    (nominal x.file).map fun n =>
      (n,seek .regular .notRequested .firstOnly 0
        (balance x.main x.file.day x.cash).openAmount n)
  else none

theorem exactResult (x n k) :
    result x=some (n,k) ↔
      valid x=true ∧ Possible x.file n ∧
      ∃ v, Received x.main x.file.day x.cash v ∧ min n (x.main.units-v)=k := by
  have r : result x=some (n,k) ↔ valid x=true ∧ nominal x.file=some n ∧
      min n (x.main.units-volume x.main x.file.day x.cash)=k := by
    cases a : valid x <;> cases b : nominal x.file <;>
      simp [result,a,b,seek,met,mode,Obligations.Surety.Route.ready,Dogma.balance,settle] <;>
      rintro rfl <;> rfl
  rw [r,eligible]
  simp [← received_iff]

theorem reduced (x n k) (ok : result x=some (n,k)) :
    (doc x.file).review=.ok (.suretyRules (doc x.file)) ∧ k≤n ∧
    k≤x.main.units-volume x.main x.file.day x.cash ∧
    (x.main.units≤volume x.main x.file.day x.cash → k=0) := by
  obtain ⟨_,p,v,h,rfl⟩ := (exactResult ..).mp ok
  rw [(received_iff ..).mpr h]
  exact ⟨refers _ _ ((eligible ..).mpr p),by omega,by omega,by omega⟩

open Example
def subject (n : Nat) := {builder with units:=n}
def due : Moment := ⟨5,1⟩
def dossier : Sale :=
  ⟨proceed dispatch ⟨7,1⟩,subject 400,order,due,[]⟩
def delivered (n : Nat) : Item Delivery := ⟨8,7,⟨6,1⟩,⟨11,2,1,.money 1,n⟩⟩
def test (n : Nat) := result {dossier with cash:=[delivered n]}
theorem face :
    result dossier=some (400,400) ∧ test 130=some (400,270) ∧ test 400=some (400,0) ∧
    result {dossier with main:=subject 450}=some (400,400) ∧
    result {dossier with main:={subject 400 with creditor:=4}}=none ∧
    result {dossier with file:={dossier.file with interest:=.conflict}}=none ∧
    result {dossier with file:={dossier.file with interest:=.no}}=none ∧
    result {dossier with file:={dossier.file with will:=false}}=none ∧
    result {dossier with cash:=[delivered 130,delivered 130]}=none ∧
    Intake.inspect (Intake.original dispatch) (history dossier.file) dossier.file.day=.nominal 400 := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Issuance.Sole.Accessory
