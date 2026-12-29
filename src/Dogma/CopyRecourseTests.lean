import Dogma.CopyRecourseSale
set_option autoImplicit false
namespace Dogma.Guarantee.Recourse.Inside.Copy.Tests

open Inside.Trial
set_option maxRecDepth 26000
set_option maxHeartbeats 12000000

def printed := {Call.act with form:=.copy}
def papers (xs : List Call.Annexure) :=
  {z with request:={Call.amended with main:={Call.amended.main with annexes:=xs}}}
def badCopy := papers [printed,Call.explanation]
def limited := {permission with permit:={written with amount:=40}}
def another := {exc with permit:={express with amount:=4}}
def read (gs : List Grant) (u := Approach.internal) (s := ExceptionScope.common) :=
  collect {badCopy with grants:=gs} sale c u s

theorem compare :
    actual badCopy=true ∧ good badCopy=false ∧ missing badCopy=false ∧
    Inside.report badCopy .internal=none ∧ combined badCopy sale c .internal .common=none ∧
    lack badCopy=true ∧
    collect z sale c .internal .common=some (100,true,true,100,0) ∧
    collect x sale c .internal .common=some (100,false,false,0,0) ∧
    read []=some (100,false,false,0,0) ∧
    read [permission]=some (100,false,false,100,0) ∧
    read [permission] .atPayment=some (100,false,true,100,0) ∧
    read [late] .atPayment=some (100,false,false,100,0) ∧
    read [late] .both=some (100,false,true,100,0) := by
  repeat' first | apply And.intro | rfl

theorem money :
    read [limited,another] .both=some (100,false,false,40,4) ∧
    read [limited,another] .both .separate=some (100,false,false,40,0) ∧
    read [permission,exc]=some (100,false,false,100,5) ∧
    read [permission,exc] .internal .separate=some (100,false,false,100,0) ∧
    read [limited,pact] .internal .separate=some (100,false,false,40,5) ∧
    read [limited,limited,another,another]=some (100,false,false,40,4) ∧
    read [{limited with permit:={limited.permit with principal:=7}},another]=
      some (100,false,false,0,4) ∧
    read [{permission with effective:=.no}]=some (100,false,false,0,0) ∧
    read [{permission with effective:=.unknown}]=none ∧
    read [{permission with effective:=.conflict}]=none := by
  repeat' first | apply And.intro | rfl

theorem unresolved :
    lack (papers [printed,printed,Call.explanation])=true ∧
    lack (papers [printed,Call.act,Call.explanation])=false ∧
    lack (papers [printed,{Call.act with conforms:=none},Call.explanation])=false ∧
    Copy.report (papers [{Call.act with conforms:=none},Call.explanation]) .internal=none ∧
    Copy.report (papers [printed,Call.act,Call.explanation]) .internal=none ∧
    Copy.report {z with stamps:=[]} .internal=none ∧
    Copy.report {badCopy with complete:=.unknown} .internal=none ∧
    Copy.report {badCopy with paid:={badCopy.paid with what:={badCopy.paid.what with received:=false}}}
      .internal=none ∧
    collect badCopy conflict c .internal .common=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Recourse.Inside.Copy.Tests
