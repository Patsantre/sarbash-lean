import Dogma.LateAfter
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
namespace Dogma.Accepted.After.Tests
open Redress Redress.Delay

def issue : Incident := ⟨Quality.goods.claim,⟨5,2⟩,.missing⟩
def harm : Loss := ⟨19,3,6,20,10,⟨5,4⟩,true,1,7⟩
def evidence (v : Evidence) : Fault.File :=
  ⟨⟨false,false,none,.unrelated,.general⟩,issue,⟨⟨5,5⟩,v⟩,some (⟨5,5⟩,.simple),
    ⟨⟨⟨5,5⟩,.no⟩,⟨⟨5,5⟩,.yes⟩⟩,[],none⟩
def appeal (x : Loss) : Edge.Record := ⟨issue,period delayed,x,t⟩
def protectedClaim : Bond := ⟨19,3,6,.derived 6,10,20,.doAct,.money 1,7⟩
def ask (x : Loss) (v := Evidence.yes) := review delayed t (evidence v) (appeal x)

theorem possible :
    lateDebt (calendar delayed) 0 ⟨5,2⟩=false ∧
    lateDebt (calendar delayed) 0 ⟨5,3⟩=false ∧
    Edge.first (calendar delayed) (period delayed) t=true ∧
    ask harm=some (.ended,.culpable,some protectedClaim) ∧
    ask harm .unknown=some (.ended,.pending,none) ∧
    ask harm .no=some (.ended,.lawful,none) ∧
    ask harm .conflict=some (.ended,.inconsistent,none) := by
  repeat' first | apply And.intro | rfl

theorem damage :
    ask {harm with id:=6}=some (.ended,.culpable,none) ∧
    ask {harm with victim:=9}=some (.ended,.culpable,none) ∧
    ask {harm with obligation:=7}=some (.ended,.culpable,none) ∧
    ask {harm with linked:=false}=some (.ended,.culpable,none) ∧
    ask {harm with atTime:=⟨5,2⟩}=some (.ended,.culpable,none) ∧
    ask {harm with atTime:=⟨5,7⟩}=some (.ended,.culpable,none) := by
  repeat' first | apply And.intro | rfl

theorem finalDecision :
    acceptedLate {delayed with decision:=receipt .unknown} t=false ∧
    acceptedLate {delayed with goods:=Quality.truck 3 false} t=false ∧
    acceptedLate {delayed with goods:={delayed.goods with place:=8}} t=false ∧
    review proper t (evidence .yes) (appeal harm)=none ∧
    review accepted t (evidence .yes) (appeal harm)=none ∧
    review delayed ⟨5,5⟩ (evidence .yes) (appeal harm)=none ∧
    review delayed t {evidence .yes with breach:={issue with event:=⟨5,1⟩}} (appeal harm)=none := by
  repeat' first | apply And.intro | rfl

def last : Moment := ⟨5,2⟩
def passed : Moment := ⟨5,3⟩
def proofAt (r : Moment) (c : Option Moment) :=
  {evidence .yes with wrongful:=⟨r,.yes⟩,grade:=none,close:=c}
def closeAt (r : Moment) (c : Option Moment) :=
  review delayed t (proofAt r c) (appeal harm)

theorem chronology :
    Edge.first (calendar delayed) (period delayed) last=false ∧
    Edge.first (calendar delayed) (period delayed) passed=true ∧
    closeAt last (some last)=some (.ended,.inconsistent,none) ∧
    closeAt last (some passed)=some (.ended,.inconsistent,none) ∧
    closeAt passed (some last)=some (.ended,.inconsistent,none) ∧
    closeAt passed none=some (.ended,.pending,none) ∧
    closeAt passed (some ⟨5,5⟩)=some (.ended,.burden,some protectedClaim) ∧
    review delayed t {evidence .yes with grade:=some (last,.simple)} (appeal harm)=
      some (.ended,.inconsistent,none) ∧
    review delayed t {evidence .yes with grade:=some (passed,.simple)} (appeal harm)=
      some (.ended,.culpable,some protectedClaim) := by
  repeat' first | apply And.intro | rfl

end Dogma.Accepted.After.Tests
