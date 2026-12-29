import Dogma.WhoTogether
import Dogma.VaryingSidesTests
set_option autoImplicit false
set_option maxRecDepth 12300
set_option maxHeartbeats 2900000
namespace Dogma.Plural.Formation.Originating.Trials
open Formation.Tests (c x y)
def situation := history c
def draft : Case := ⟨situation,tort,tort,55,[]⟩
def accept (z : Case) (ps : List Person) :=
  {z with votes:=ps.map (fun p => ⟨p,text z,true⟩)}
def ok := accept draft [10,11,20,21]
def incomplete := accept draft [10,20,21]
def relation := [(10,20),(10,21),(11,20),(11,21)]
def notCause := {situation with record:=[damage x,damage {y with caused:=false},title c 20,title c 21]}
def shift := {draft with facts:=notCause}
def other := accept shift [10,20,21]

theorem harm :
    parties situation tort = some relation ∧
    assess draft = ⟨some relation,none⟩ ∧ assess ok = ⟨some relation,some relation⟩ ∧
    assess incomplete = ⟨some relation,none⟩ ∧
    assess {ok with version:=56} = ⟨some relation,none⟩ ∧
    assess {incomplete with facts:={situation with willing:=[10,11,20,21]}} =
      ⟨some relation,none⟩ ∧
    assess other = ⟨some [(10,20),(10,21)],some [(10,20),(10,21)]⟩ ∧
    assess {other with votes:=ok.votes} = ⟨some [(10,20),(10,21)],none⟩ := by
  repeat' first | apply And.intro | rfl

def employerRule : Statute := ⟨[.onDuty,.caused],[.employer],[.owner]⟩
def plus : EvidenceFile :=
  {situation with
    people:=30::situation.people,
    record:=⟨situation.event,30,.employer⟩::⟨situation.event,11,.onDuty⟩::situation.record}
def work : Case := ⟨plus,employerRule,tort,55,[]⟩
def mixed := accept work [10,11,20,21]
def away := {plus with record:=
  ⟨plus.event,30,.employer⟩::⟨⟨89,7⟩,11,.onDuty⟩::situation.record}

theorem changes :
    parties plus tort = some relation ∧
    assess mixed = ⟨some [(30,20),(30,21)],some relation⟩ ∧
    parties away employerRule = some [] ∧
    parties {plus with complete:=.unknown} employerRule = none ∧
    parties {plus with people:=situation.people} employerRule = none ∧
    (assess (accept work [30,10,20,21])).chosen = none ∧
    (assess (accept work [10,11,20,21,30])).chosen = none := by
  repeat' first | apply And.intro | rfl

theorem notIndependent :
    results [ok,other] 11 20 = [(true,true),(false,false)] ∧
    results [incomplete,other] 11 20 = [(true,false),(false,false)] ∧
    results [ok,mixed] 11 20 = [(true,true),(false,true)] ∧
    results [ok,{draft with facts:={situation with complete:=.unknown}}] 11 20 =
      [(true,true)] := by
  repeat' first | apply And.intro | rfl

def reverse : Statute := ⟨[],[.received],[.atExpense]⟩
def returnCase : EvidenceFile :=
  ⟨⟨99,7⟩,[10,11,20],[⟨⟨99,7⟩,20,.received⟩,⟨⟨99,7⟩,10,.atExpense⟩,
    ⟨⟨99,8⟩,11,.atExpense⟩],.yes,[]⟩
theorem reverseRoles :
    parties returnCase reverse = some [(20,10)] ∧
    parties {returnCase with willing:=[10,11,20]} reverse = some [(20,10)] ∧
    parties returnCase tort = some [] := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Formation.Originating.Trials
