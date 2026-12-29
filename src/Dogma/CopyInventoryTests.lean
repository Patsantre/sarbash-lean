import Dogma.CopyInventoryResult
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 7200000
namespace Dogma.Guarantee.Recourse.Inside.Copy.Inventory.Tests
open Inside.Trial (sale c permission exc)

def page8 (v : Option Bool) := {Call.explanation with conforms:=v,stated:=[]}
def carbon := {Call.act with form:=.copy}
def letter (xs : List Call.Annexure) : Call.Request :=
  {Call.file with main:={Call.sheet with annexes:=xs}}
def signed (p : Call.Rule) := Reliance.Trial.make {Reliance.Trial.sent with filing:=p}
def just40 : Grant := {permission with permit:={permission.permit with amount:=40}}
def just4 : Grant := {exc with permit:={exc.permit with amount:=4}}
def make (xs : List Call.Annexure) (gs := [just40,just4]) : File :=
  {document:=signed Call.prescribed,face:=100,issuance:=Cost.Trials.usual,request:=letter xs,
   stamps:=[Review.old,Unified.eight],paid:=Ledger.money 1 14 2 8 100,grants:=gs,
   cut:=⟨16,1⟩,complete:=.yes}
def spare := make [carbon,page8 none]
def result (x : File) (s := ExceptionScope.common) := read x sale c .internal s
def old (x : File) := collect x sale c .internal .common

theorem known :
    old spare=none ∧ lack spare=true ∧ actual spare=false ∧
    spare.paid.what.units=100 ∧ c.paid.what.units=5 ∧
    result spare=some (100,false,false,40,4) ∧
    result spare .separate=some (100,false,false,40,0) ∧
    result (make [carbon,page8 none] [])=some (100,false,false,0,0) ∧
    result (make [carbon,page8 none,page8 none])=some (100,false,false,40,4) ∧
    result (make [{carbon with conforms:=none},page8 none])=some (100,false,false,40,4) := by
  repeat' first | apply And.intro | rfl

theorem sameResult (ys) (h : Call.Bundle.Revision.Closed (leaves spare) ys) :
    old (put spare ys)=some (100,false,false,40,4) :=
  (allCases _ _ _ _ _ _ known.2.1).mp known.2.2.2.2.2.1 ys h

def original := make [{Call.act with conforms:=none},page8 none]
def incomplete := {spare with request:={spare.request with
    main:={spare.request.main with inventoryKnown:=false}}}

theorem guard :
    lack original=false ∧ result original=none ∧
    result incomplete=none ∧
    result {spare with complete:=.unknown}=none ∧
    result (make [carbon,page8 none] [{just40 with effective:=.conflict}])=none ∧
    result (make [carbon,page8 none] [{just40 with effective:=.no},just4])=
      some (100,false,false,0,4) ∧
    result (make [carbon,page8 (some true)])=result spare ∧
    result (make [carbon,page8 (some false)])=result spare := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Recourse.Inside.Copy.Inventory.Tests
