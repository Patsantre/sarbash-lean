import Dogma.FinancialRelease
set_option autoImplicit false
namespace Dogma.Redress.Release

def status (x : File) (t : Moment) (es : List (Item Delivery)) :=
  let (p,d) := account .joined (ledger x t es)
  match released .both .joined x t es with
  | .unknown => [p,d,0,2]
  | .yes => [p,d,0,1]
  | .no => [p,d,1,0]
  | .conflict => []



inductive Explanation where | acceptance | compensation | both | neither deriving DecidableEq, Repr
def reason (ended paid : Bool) :=
  if ended then (if paid then Explanation.both else .acceptance)
  else if paid then Explanation.compensation else .neither
def response (v : Accepted.View) (f : Accepted.File) (final paid : Bool) :=
  let e := Accepted.classify v f final
  if e=.noConclusion then none else some (reason (e=.ended) paid)

theorem independent (f : Accepted.File) (yes : Bool)
    (v : Accepted.View) (p : Accepted.classify v f yes≠.noConclusion)
    (r d) (x : File) (t es) (linked : x.main=f.order.claim) (ordinaryRule : x.arrangement=.usual)
    (defective : x.incident.kind=.defective) :
    response v f yes ((released r d x t es).allows true) =
      some (if Accepted.classify v f yes=.ended then Explanation.acceptance else .neither) ∧
    x.main=f.order.claim := by
  have h := notEnough r d x t es ordinaryRule (by rw [defective];decide)
  refine ⟨?_,linked⟩
  simp [response,h,reason,p]

namespace Trials
open Redress.Cases (part)
def sale (kind : Breach := .missing) (a : Rule := .usual) (scope : Evidence := .yes) : File :=
  ⟨part,⟨part,⟨11,0⟩,kind⟩,a,11,12,1,100,400,scope⟩
def wire (id day k n : Nat) : Item Delivery :=
  ⟨id,4,⟨day,0⟩,⟨k,2,3,.money 1,n⟩⟩
def payments (p d : Nat) := [wire 1 15 11 p,wire 2 18 12 d]
def endDay := Moment.mk 20 0
def covers (defect clause payment : Nat) :=
  status (sale (if defect=1 then .defective else .missing) (if clause=1 then .replace else .usual))
    endDay (payments 100 payment)
def gross (day p d scope : Nat) :=
  status (sale .missing .usual (if scope=2 then .unknown else if scope=1 then .yes else .no))
    ⟨day,0⟩ (payments p d)
def sample : File := {sale .missing with fine:=3,separateLoss:=6}
def special := {sample with incident:={sample.incident with debt:={part with key:=55,basis:=.guarantee}}}

theorem economic :
    released .economic .joined sample endDay (payments 4 5)=.yes ∧
    released .economic .distinct sample endDay (payments 4 5)=.no ∧
    released .economic .joined sample endDay (payments 4 4)=.no ∧
    released .both .distinct sample endDay (payments 0 6)=.no ∧
    released .economic .distinct sample endDay (payments 0 6)=.yes ∧
    released .both .distinct {sample with fine:=0} endDay (payments 0 6)=.yes ∧
    released .paymentOfEach .distinct {sample with fine:=0} endDay (payments 0 6)=.no ∧
    released .both .joined sample endDay (payments 0 9)=.yes ∧
    released .both .distinct sample endDay (payments 0 9)=.no ∧
    released .both .joined {sample with fine:=0,separateLoss:=0} endDay []=.no ∧
    released .both .joined sample endDay (payments 3 6)=.yes ∧
    released .both .joined special endDay (payments 3 6)=.no ∧
    released .both .joined {sample with arrangement:=.keep} endDay (payments 3 6)=.no ∧
    released .both .joined {sample with coverage:=.unknown} endDay (payments 3 6)=.unknown ∧
    released .both .joined {sample with coverage:=.unknown} endDay (payments 3 5)=.no ∧
    released .both .joined sample endDay [wire 1 15 11 3,wire 1 18 12 6]=.conflict ∧
    released .both .joined sample endDay [wire 1 10 11 3,wire 2 18 12 6]=.no ∧
    released .both .joined sample endDay [wire 1 15 11 3,{wire 2 18 12 6 with deal:=2}]=.no := by
  repeat' first | apply And.intro | rfl

theorem sameNumber :
    let wrong := {special with incident:={special.incident with debt:={special.incident.debt with key:=7}}}
    released .both .joined sample endDay (payments 3 6)=.yes ∧
    released .both .joined special endDay (payments 3 6)=.no ∧
    released .both .joined wrong endDay (payments 3 6)=.conflict ∧
    released .both .joined {wrong with arrangement:=.replace} endDay (payments 3 6)=.conflict := by
  repeat' first | apply And.intro | rfl

theorem allocations :
    covers 1 0 400=[0,0,1,0] ∧ covers 1 1 400=[0,0,0,1] ∧
    covers 0 0 399=[0,1,1,0] ∧ gross 17 101 399 1=[0,399,1,0] ∧
    gross 18 101 399 1=[0,0,0,1] ∧ gross 18 99 401 1=[0,0,0,1] ∧
    gross 18 99 400 2=[1,0,1,0] ∧ gross 18 100 400 2=[0,0,0,2] ∧
    response .acceptance Accepted.accepted true false=some .acceptance ∧
    response .qualitySurvives Accepted.accepted true false=some .neither ∧
    response .qualitySurvives Accepted.delayed true false=some .acceptance ∧
    response .acceptance Accepted.delayed true false=some .acceptance := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Redress.Release
