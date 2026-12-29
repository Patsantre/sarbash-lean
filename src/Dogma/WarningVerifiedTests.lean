import Dogma.WarningVerified
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Secondary.Warning.Trials
open Dogma.Secondary.Trials Special
def facts : Basis := ⟨due,some ⟨call,none⟩,.no,.unknown,0⟩
def request : Folder := ⟨facts,stage,money 100,endAt,notified,[],poor 70⟩
def count (b : Folder) (v := Horizon.paid) :=
  (decideCase v b).map fun z => (z.gross,z.mayObject,z.challenged,z.net)
def byOrigin (o : Origin) := {stage with obligation:={stage.obligation with basis:=o}}

theorem identities :
    supported (byOrigin .benefit) endAt (money 100)=true ∧
    scenario (byOrigin .benefit) notified []=some none ∧
    scenario (byOrigin (.company [3] 100 100)) [] []=some none ∧
    count {request with demand:=byOrigin .benefit}=none ∧
    count {request with demand:=byOrigin (.company [3] 100 100)}=none ∧
    count {request with demand:=byOrigin (.company [4] 100 90)}=none ∧
    count {request with demand:=byOrigin (.company [3] 100 90)}=some (100,false,0,100) ∧
    count {request with demand:=secure true}=none ∧
    count {request with demand:=secure false}=none ∧
    count request=some (100,false,0,100) ∧
    count {request with warned:=[]}=some (100,true,30,70) ∧
    count {request with warned:=[],defence:=poor 0}=some (100,true,100,0) ∧
    count {request with warned:=[],defence:={poor 70 with reduced:=true}}=some (70,true,0,70) ∧
    count {request with paid:={money 100 with uid:=3}}=none ∧
    count {request with paid:={money 100 with what:=⟨7,3,4,.money 1,100⟩}}=none ∧
    count {request with basis:={facts with first:=none}}=none ∧
    count {request with basis:={facts with first:=some ⟨{call with time:=stage.called},none⟩}}=none ∧
    count {request with basis:={facts with available:=10}}=none ∧
    count {request with basis:={facts with available:=10},demand:={stage with amount:=90}}=
      some (90,false,0,90) := by
  repeat' first | apply And.intro | rfl

def litigated (d : Moment) (gs : List DeliveryRecord) :=
  {request with demand:={stage with suit:=some (23,d)},summons:=gs}
def lateJoin := {summoned with time:=⟨19,1⟩}
theorem summonsTest :
    duties (litigated ⟨18,1⟩ []).demand ⟨18,1⟩ notified []=true ∧
    count (litigated ⟨18,1⟩ [])=none ∧
    count (litigated ⟨18,1⟩ []) .review=some (100,true,30,70) ∧
    count (litigated ⟨18,1⟩ [lateJoin]) .review=some (100,false,0,100) ∧
    count (litigated ⟨14,1⟩ [lateJoin])=some (100,true,30,70) ∧
    count (litigated ⟨14,1⟩ [lateJoin]) .review=some (100,false,0,100) ∧
    count (litigated ⟨14,1⟩ [{lateJoin with time:=endAt}]) .review=some (100,false,0,100) ∧
    count (litigated ⟨14,1⟩ [{lateJoin with time:=⟨22,2⟩}]) .review=some (100,true,30,70) ∧
    count (litigated ⟨14,1⟩ [summoned])=some (100,false,0,100) ∧
    count (litigated ⟨14,1⟩ [{summoned with what:=⟨3,2,22⟩}])=some (100,true,30,70) ∧
    count {litigated ⟨14,1⟩ [summoned] with warned:=[proof 18 2]} .review=some (100,true,30,70) := by
  repeat' first | apply And.intro | rfl

def maximumAt (d : Nat) (x : Dogma.Evidence) (v : Law) (basis := facts) :=
  quota {basis with applies:=x,special:=v} {stage with called:=⟨d,3⟩}
theorem displace :
    maximumAt 18 .no .unknown=some 100 ∧
    maximumAt 18 .yes (.maximum 70)=some 70 ∧
    maximumAt 18 .yes (.maximum 70) {facts with first:=none}=some 0 ∧
    maximumAt 18 .yes (.replaceCall (award 70 1))=some 0 ∧
    maximumAt 18 .no (.replaceCall (award 70 1))=some 100 ∧
    maximumAt 18 .unknown (.replaceCall (award 70 1))=none ∧
    maximumAt 18 .conflict (.replaceCall (award 70 1))=none ∧
    maximumAt 17 .yes (.replaceCall (award 70 1)) {facts with first:=none}=some 70 ∧
    maximumAt 17 .yes (.replaceCall (award 70 0))=some 0 ∧
    maximumAt 17 .yes (.replaceCall {award 70 1 with obligor:=4})=some 0 ∧
    maximumAt 17 .yes (.replaceCall {award 70 1 with key:=8})=some 0 ∧
    maximumAt 17 .yes (.replaceCall (award 70 1)) {facts with available:=20}=some 50 := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.Warning.Trials
