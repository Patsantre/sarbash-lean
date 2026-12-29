import Dogma.GuaranteeDiscovery
import Dogma.GuaranteeMaturityTests
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5300000
namespace Dogma.Guarantee.Pause.Scrutiny.Trial
open Guarantee.Review (old)
open Guarantee.Call (amended)
def home := {Maturity.Trial.x with copy:=Maturity.Trial.sent Call.prescribed 20}
def wrong := {home with stamps:=[old,{Unified.eight with contents:=false}]}
def changed (f : Call.Request) := {home with request:=f}
def allThree := {wrong with request:={amended with requested:=101},copy:=Maturity.Trial.onArrival.copy}
def properOnly := some [Reason.request]
theorem separate :
    reasons home=some [] ∧ reasons {home with linked:=12}=properOnly ∧
    reasons (changed {amended with main:={amended.main with fromParty:=4}})=properOnly ∧
    reasons (changed {amended with main:={amended.main with toParty:=4}})=none ∧
    reasons (changed {amended with ground:=13})=properOnly ∧
    reasons (changed {amended with requested:=101})=properOnly ∧
    reasons (changed {amended with form:=.oral})=properOnly ∧
    reasons (changed {amended with main:={amended.main with inventoryKnown:=false}})=none ∧
    reasons (changed Call.file)=some [.annex] ∧
    reasons {home with stamps:=[old]}=none ∧
    reasons {home with stamps:=[{old with actual:=some false},Unified.eight]}=some [] ∧
    reasons {home with stamps:=[{old with particulars:=false},Unified.eight]}=some [.annex] ∧
    reasons {home with stamps:=[{old with form:=false},Unified.eight]}=some [.annex] ∧
    reasons wrong=some [.annex] ∧ reasons Maturity.Trial.byPost=some [] ∧
    reasons Maturity.Trial.onArrival=some [.late] ∧ reasons allThree=some [.request,.annex,.late] ∧
    mustRefuse (issues allThree) .command=true ∧ mustRefuse (issues allThree) .power=false := by
  repeat' first | apply And.intro | rfl

def b : Moment := ⟨16,9⟩
def a : Span := ⟨.different,{},none,9⟩
def letter : Letter := ⟨5,8,3,1,true,none,b,false⟩
def review (k : Moment) (u := Closure.discovered) (x := wrong) :=
  found x .annex k b a .actual u
def tell (m : Letter) (r := Reason.annex) (k : Moment := ⟨16,1⟩) :=
  reports wrong .annex k b a r m

theorem onTime :
    tell letter=true ∧ tell letter .request=false ∧ tell {letter with sender:=2}=false ∧
    tell {letter with toParty:=2}=false ∧ tell {letter with request:=7}=false ∧
    tell {letter with time:=⟨16,0⟩}=false ∧ tell {letter with time:=⟨16,10⟩}=false ∧
    tell {letter with stated:=false}=false ∧
    tell {letter with time:=⟨19,0⟩} .annex ⟨18,9⟩=false := by
  repeat' first | apply And.intro | rfl

theorem whenFound :
    review b .forfeited=true ∧ review ⟨18,9⟩=true ∧ review ⟨18,9⟩ .forfeited=false ∧
    review ⟨19,0⟩=true ∧ review ⟨19,1⟩=false ∧
    review ⟨18,9⟩ .discovered home=false ∧
    review ⟨18,9⟩ .discovered {wrong with signs:=[]}=false ∧
    review ⟨18,9⟩ .discovered {wrong with paid:=[Ledger.money 7 18 2 8 100]}=false ∧
    review ⟨18,9⟩ .discovered {wrong with release:=some ⟨16,4⟩}=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Pause.Scrutiny.Trial
