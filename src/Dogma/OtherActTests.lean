import Dogma.OtherActThing
import Dogma.PartnerDealTests
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 14000
namespace Dogma.PartnerDeal.OtherAct.Trials
open Secondary
open PartnerDeal.Tests (art cover sale request painting handed hand askThing cut history)
def rule (t : Secondary.Origin) :=
  {cover art 4 with link:={(cover art 4).link with basis:=t}}
def list (g : Cover) (b := sale) := {b with grounds:=[cover art 3,g]}
def additional := rule .regulation
def requestAt (b : Book) (t := cut) (ver:=Version.citation) :=
  transfer ver painting b {request with time:=t}
def asset := list additional
def noneHeard := {asset with letters:=[{history art 11 1 1 with answer:=none}]}

theorem variants :
    PartnerDeal.transfer painting asset request=none ∧
    prelim .citation .receipt additional.link ⟨2,0⟩ request.time (some (history art 11 1 1))=some 1 ∧
    requestAt asset=some true ∧ requestAt asset cut .summary=none ∧
    requestAt (list (rule .clause))=some true ∧ requestAt (list (rule .clause)) cut .summary=none ∧
    requestAt (list (rule .contract)) cut .summary=some true ∧
    requestAt (list (rule .statute)) cut .summary=some true ∧
    requestAt (list (rule .benefit))=none ∧
    requestAt (list {additional with link:={additional.link with effective:=false}})=none := by
  repeat' first | apply And.intro | rfl

theorem waiting :
    requestAt asset ⟨4,1⟩=some false ∧ requestAt asset ⟨4,2⟩=none ∧
    requestAt asset ⟨4,3⟩=some true ∧
    requestAt noneHeard ⟨5,0⟩=some false ∧ requestAt noneHeard ⟨5,1⟩=some true ∧
    requestAt (list additional (handed hand)) ⟨6,1⟩=some true ∧
    requestAt (list additional (handed hand)) cut=some false ∧
    requestAt (list additional (handed {hand with deal:=18})) cut=some true := by
  repeat' first | apply And.intro | rfl

theorem links :
    transfer .citation painting asset (askThing (.thing 92) 1)=none ∧
    transfer .citation painting asset (askThing (.thing 91) 2)=none ∧
    transfer .citation painting asset {request with what:={request.what with first:=12}}=none ∧
    transfer .citation painting asset {request with what:={request.what with
      body:={request.what.body with byWhom:=5}}}=none ∧
    requestAt (list {additional with untilTime:=some cut})=none ∧
    requestAt (list {additional with untilTime:=some ⟨6,6⟩})=some true ∧
    requestAt {asset with grounds:=[additional,rule .contract]}=none ∧
    requestAt {asset with full:=.unknown}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.PartnerDeal.OtherAct.Trials
