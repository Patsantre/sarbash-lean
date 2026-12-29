import Dogma.ImpedimentChronology
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Impediment.Surveys.Tests
open Impediment.Trials (picture sale lost way short nobody t seller)
def initial : Survey := ⟨picture,sale.formed,false,[way],true,true⟩
def gone : Survey := ⟨picture,Impediment.Trials.lost.when,false,[short],true,true⟩
def prohibited := {gone with routes:=[short,{way with legal:=false}]}
def detour := {gone with routes:=[short,{way with cost:=99999999}]}
def answer (b : Survey) (a := initial) := outcome .oldEnds a b t nobody

theorem routes :
    examine gone=.physicalLoss ∧ answer gone=some .ended ∧
    examine prohibited=.legalQuestion ∧ answer prohibited=none ∧
    examine detour=.possible ∧ answer detour=some .ordinary ∧
    answer {gone with complete:=false}=none ∧
    answer {detour with complete:=false}=some .ordinary ∧
    answer {gone with permanent:=false}=some .ordinary ∧
    answer gone {initial with routes:=[short]}=some .never ∧
    answer gone {initial with routes:=[short],complete:=false}=none ∧
    answer gone {initial with date:=Impediment.Trials.lost.when}=none ∧
    answer {gone with duty:={picture with debtor:=9}}=none ∧
    answer {gone with routes:=[{way with object:=.thing 82}]}=some .ended ∧
    answer {gone with personal:=true}=none ∧
    answer {detour with personal:=true} {initial with personal:=true,routes:=[{way with who:=3}]}=some .ended ∧
    outcome .tieRemains initial gone t seller=some .noPerformance ∧
    outcome .oldEnds initial gone t seller=some .ended := by
  repeat' first | apply And.intro | rfl
end Dogma.Impediment.Surveys.Tests
