import Dogma.MixedPowers
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Redress.Shared.Division.Tests
open Fault.Trials (day file yes no harm breach)
open Shared.Trials (context broad faultOnly theft)

def l := {harm with units:=8}
def ordinary : Fault.File := {file false no no 6 with grade:=some (day 5,.simple)}
def q : Hearing := ⟨ordinary,l,⟨breach,l,day 6,theft,.no,.no,none⟩,day 7⟩
def both := {theft with grewThroughCreditor:=true,reasonable:=true,skipped:=true,couldPrevent:=true}
def issue (a : Facts) (g o : Evidence) : Hearing :=
  {q with assessment:={q.assessment with facts:=a,growth:=g,omission:=o}}
def later := {both with creditorCaused:=false,priorDuty:=false,blame:=.no}
def review (x : Hearing) (v:=context) := (hear v x).map Prod.snd
def clear : Powers := ⟨.neither,false,false⟩
def shared : Powers := ⟨.must,false,false⟩

theorem independent :
    review q=[shared] ∧
    review (issue {theft with creditorCaused:=false} .no .no)=[clear] ∧
    review (issue {theft with blame:=.unknown} .no .no)=[clear,shared] ∧
    review (issue {theft with blame:=.conflict} .no .no)=[] ∧
    review (issue both .yes .yes)=[⟨.must,true,true⟩] ∧
    review (issue later .no .no)=[⟨.neither,false,true⟩] ∧
    review (issue later .no .no) faultOnly=[clear] ∧
    review (issue later .yes .no) faultOnly=[⟨.neither,true,false⟩] ∧
    review (issue later .no .yes) faultOnly=[⟨.neither,false,true⟩] ∧
    review (issue later .yes .yes) faultOnly=[⟨.neither,true,true⟩] ∧
    review (issue {later with priorDuty:=true} .no .yes) faultOnly=
      review (issue later .no .yes) faultOnly ∧
    review (issue {later with couldPrevent:=false} .no .yes)=[clear] := by
  repeat' first | apply And.intro | rfl

def special (b : Fault.Basis) (x:=q) :=
  let y := file false yes yes 6
  {x with file:={y with facts:={y.facts with basis:=b}}}
def law := special (.statute 8 .risk)
def contract := special (.pact 9 .risk)
def role (z : Hearing) := (review z,review z broad)
theorem business :
    review (special .general)=[] ∧ review (special (.statute 8 .fault))=[] ∧
    role law=([shared],[⟨.may,false,false⟩]) ∧ role law=role contract ∧
    role {q with file:=file true yes yes 6}=role law ∧
    role (special (.pact 9 .risk) (issue later .yes .no))=
      ([⟨.neither,true,true⟩],[⟨.neither,true,true⟩]) ∧
    review {law with hearing:=day 5}=[] ∧
    review {q with assessment:={q.assessment with date:=day 3}}=[] ∧
    review {q with loss:={l with units:=7}}=[] ∧
    review {q with file:={ordinary with breach:={breach with kind:=.defective}}}=[] ∧
    review {q with file:={ordinary with wrongful:=no}}=[] := by
  repeat' first | apply And.intro | rfl

def same :=
  let i := {breach with debt:={breach.debt with creditor:=2}}
  let loss := {l with victim:=2}
  Hearing.mk {ordinary with breach:=i} loss ⟨i,loss,day 6,theft,.no,.no,none⟩ (day 7)
theorem self :
    (Fault.award .business .text same.file same.hearing same.loss).isSome=false ∧
    hear context same=[] := by constructor <;> rfl
end Dogma.Redress.Shared.Division.Tests
