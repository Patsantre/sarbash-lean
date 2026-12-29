import Dogma.SecondaryPriorityLaw
import Dogma.SecondaryOwnerTests
set_option autoImplicit false
set_option maxHeartbeats 6800000
namespace Dogma.Secondary.Special.Priority.Tests
open Secondary.Trials (call reply last due)
open Assets.Tests (q file entry absent)
def scope := matter q.a
def active : Norm := ⟨211,.grant 10,.code,scope,.procedure,⟨1,1⟩,⟨20,2⟩,.yes⟩
def statute := {active with id:=212,source:=.statute,rule:=.other 11}
def closed := {active with finish:=⟨17,9⟩}
def contract := {active with source:=.contract}
def limit := {active with topic:=.amount}
def disputed := {active with governs:=.unknown}
def other := {active with scope:={scope with debtor:=4}}
def matterFile (ns : List Norm) (t := Moment.mk 18 0) : Review := ⟨q.a,t,ns,.yes⟩

theorem choice :
    select (matterFile [])=some .ordinary ∧ select (matterFile [active])=some (.special active) ∧
    select (matterFile [statute])=some (.special statute) ∧
    select (matterFile [closed] ⟨17,9⟩)=some (.special closed) ∧
    select (matterFile [closed] ⟨17,10⟩)=some .ordinary ∧
    select (matterFile [contract])=some .ordinary ∧ select (matterFile [limit])=some .ordinary ∧
    select (matterFile [other])=some .ordinary ∧
    select (matterFile [{active with source:=.regulation}])=some .ordinary ∧
    select (matterFile [{active with topic:=.recourse}])=some .ordinary ∧
    select (matterFile [{active with scope:={scope with deal:=18}}])=some .ordinary ∧
    select (matterFile [{active with scope:={scope with obligation:=3}}])=some .ordinary ∧
    select (matterFile [{active with governs:=.no}])=some .ordinary ∧
    select (matterFile [{other with governs:=.unknown}])=some .ordinary ∧
    obstacle {matterFile [] with complete:=.unknown}=some .incomplete ∧
    obstacle (matterFile [disputed])=some .unknown ∧
    obstacle (matterFile [{active with governs:=.conflict}])=some .unknown ∧
    obstacle (matterFile [active,statute])=some .concurrent ∧
    obstacle (matterFile [statute,active])=some .concurrent ∧
    obstacle (matterFile [active,active])=some .duplicate ∧
    obstacle (matterFile [{active with start:=⟨20,3⟩}])=some .interval := by
  repeat' first | apply And.intro | rfl

def act : Order := ⟨211,10,scope,⟨7,1,3,⟨12,0⟩,⟨17,9⟩,70,true⟩⟩
def submitted (n : Norm) (d : Nat) : Petition :=
  ⟨matterFile [n] ⟨d,3⟩,due,some ⟨call,some (reply 100 (some last))⟩,0,10,.documented act⟩
def test (n : Norm) (day : Nat) (doc := Proof.documented act) :=
  screen {submitted n day with evidence:=doc}

theorem normAndAct :
    test active 11=some (.special active,some 0) ∧
    test active 12=some (.special active,some 70) ∧ test active 17=test active 12 ∧
    test active 18=some (.special active,some 0) ∧ test closed 18=some (.ordinary,some 100) ∧
    test active 12 .absent=some (.special active,some 0) ∧
    test active 12 .missing=some (.special active,none) ∧
    test active 12 (.documented {act with target:={scope with debtor:=4}})=some (.special active,none) ∧
    test active 12 (.documented {act with target:={scope with deal:=18}})=some (.special active,none) ∧
    test active 12 (.documented {act with provision:=212})=some (.special active,none) ∧
    test active 12 (.documented {act with basis:={act.basis with obligor:=4}})=some (.special active,none) ∧
    test disputed 12=none ∧
    screen {submitted active 12 with history:=none}=some (.special active,some 70) ∧
    screen {submitted limit 12 with history:=none}=some (.ordinary,some 0) ∧
    screen {submitted active 12 with available:=25}=some (.special active,some 45) := by
  repeat' first | apply And.intro | rfl

def propertyRule := {active with id:=215,rule:=.assets 10}
def owner (u : Assets.Question) (ns := [propertyRule]) (v := Assets.View.refusal) :=
  ownerGate u ns .yes 10 v
def sufficient := file [entry 100 66]
theorem actualOwner :
    owner q=some (.special propertyRule,some .yes) ∧
    owner sufficient=some (.special propertyRule,some .no) ∧
    owner sufficient []=some (.ordinary,some .yes) ∧
    owner sufficient [contract]=some (.ordinary,some .yes) ∧
    owner absent=some (.special propertyRule,some .no) ∧
    owner absent [propertyRule] .includingSilence=some (.special propertyRule,some .yes) ∧
    owner absent []=some (.ordinary,some .yes) ∧
    owner {q with estate:={q.estate with verified:=.unknown}}=some (.special propertyRule,none) ∧
    owner q [active]=some (.special active,none) ∧
    test propertyRule 12=some (.special propertyRule,none) ∧
    owner q [disputed]=none ∧ owner q [propertyRule,statute]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Secondary.Special.Priority.Tests
