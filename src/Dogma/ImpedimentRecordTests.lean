import Dogma.ImpedimentRecord
import Dogma.ImpedimentSurveyTests
import Dogma.ImpedimentLoadingTests
import Dogma.ImpedimentCounterTests
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Dogma.Impediment.Price.Record.Tests
open Impediment.Trials (lost picture sale t buyer nobody way loader cash instalment)
open Surveys.Tests (initial gone prohibited detour)
open Loading.Tests (file)
open OffsetPrice.Tests (harm)
open Counter.Tests (hand goods)

def start := {initial with routes:=[way,{way with who:=3}]}
def before : Item Delivery := ⟨10,17,⟨15,0⟩,⟨7,3,2,.thing 81,1⟩⟩
def swap (xs : List (Item Delivery)) : Sale := ⟨sale,Counter.Tests.goods,none,xs⟩
def gave := {hand 2 with time:=⟨8,0⟩}
def ret (ys : List (Item Delivery)) := retained start gone (swap (gave::ys)) lost t buyer
def review (s : Survey) (p := file) := assess start s .loading p harm 7

theorem prior :
    ret []=some (⟨2,0,0⟩,2) ∧ ret [before]=none ∧
    Counter.evaluate (swap [gave,before]) lost t buyer=none ∧
    ret [{before with time:=lost.when}]=none ∧
    ret [{before with time:=⟨15,3⟩}]=some (⟨2,0,0⟩,2) ∧
    ret [{before with what:={before.what with recipient:=4}}]=some (⟨2,0,0⟩,2) ∧
    ret [{before with what:={before.what with object:=.thing 82}}]=some (⟨2,0,0⟩,2) ∧
    retained start prohibited (swap [gave]) lost t buyer=none ∧
    retained start gone (swap [gave]) lost t nobody=some (⟨2,0,0⟩,0) := by
  repeat' first | apply And.intro | rfl

def disputed := {file with act:={loader with atFault:=false},finding:=⟨⟨16,1⟩,.conflict⟩}
def delivered := {file with contract:={file.contract with paid:=[cash 12,before,instalment]}}
theorem route :
    prohibited.loss=gone.loss ∧
    byRoutes .oldEnds sale prohibited t nobody=none ∧
    byRoutes .oldEnds sale gone t nobody=some .ended ∧
    review gone=some (12,6) ∧ review prohibited=none ∧ review Surveys.Tests.detour=none ∧
    review {gone with complete:=false}=none ∧ review {gone with permanent:=false}=none ∧
    review gone {file with event:={lost with occurred:=false}}=none ∧
    review gone {file with event:={lost with when:=⟨15,3⟩}}=none ∧
    review gone disputed=none ∧ Loading.decision .loading disputed=none ∧
    review gone delivered=none ∧ Loading.decision .loading delivered=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Impediment.Price.Record.Tests
