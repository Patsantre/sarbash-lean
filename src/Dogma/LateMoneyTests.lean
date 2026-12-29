import Dogma.LateMoneyJoin
set_option autoImplicit false
namespace Dogma.Redress.Release.JointAnswer

theorem replacement (v s f t) (h : Admitted s f t) :
    (∃ p ∈ (study v (some s) f t).cases, p.paymentReleases = true) ↔
      s.rule = .replace ∧ Settled s f ∧ s.scope.allows true = true := by
  constructor
  · rintro ⟨p,m,b⟩
    obtain ⟨_,_,e,he,q⟩ := (study_iff ..).mp m
    obtain ⟨r,u,rfl⟩ := q.mp b
    exact ⟨r,u,he⟩
  · rintro ⟨r,u,a⟩
    obtain ⟨p,m⟩ := (complete v s f t).mpr h
    exact ⟨⟨p.act,true⟩,(study_iff ..).mpr
      ⟨h,((paired_iff ..).mp m).2.1,true,a,by simp [r,u]⟩,rfl⟩

namespace Trials
open Dogma.Accepted (file t fine loss accepted delayed)
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def terms : Terms := ⟨.usual,.unknown,2,3⟩
def special : Terms := {terms with rule:=.replace,scope:=.yes}
def received := file 3 false .yes
def explanations (v : Accepted.View) (s : Terms) (f : Accepted.File) :=
  let a := study v (some s) f t
  (a.cases.map Pair.explained, a.money)
def late (y : Evidence) := file 3 false y

theorem replay :
    result .acceptance received t = ([],.conflict) ∧
    result .qualitySurvives received t = ([],.conflict) ∧
    explanations .acceptance terms received = ([some .acceptance],some .no) ∧
    explanations .qualitySurvives terms received = ([some .acceptance],some .no) ∧
    explanations .quotation terms received = ([none],some .no) ∧
    (study .acceptance (some terms) received t).figures = some ⟨2,3,2,3⟩ ∧
    (study .acceptance (some terms) received t).cases.map Pair.obligation = [.ended] := by
  repeat' first | apply And.intro | rfl

theorem receipt :
    explanations .acceptance terms (late .no) = ([some .neither],some .no) ∧
    explanations .acceptance terms (late .unknown) =
      ([some .neither,some .acceptance],some .no) ∧
    explanations .acceptance terms (late .conflict) = ([],none) ∧
    explanations .acceptance terms accepted = ([some .acceptance],some .no) ∧
    explanations .qualitySurvives terms accepted = ([some .neither],some .no) ∧
    explanations .qualitySurvives terms (file 3 true .yes) = ([some .neither],some .no) ∧
    explanations .qualitySurvives terms Accepted.delayed = ([some .acceptance],some .no) := by
  repeat' first | apply And.intro | rfl

def partialLoss := {loss with what:={loss.what with paid:=2}}
def charge (e : Item Accepted.Sum) := {late .no with awards:=[fine,e]}

theorem specialTerms :
    explanations .acceptance special (late .no) = ([some .compensation],some .yes) ∧
    explanations .acceptance special received = ([some .both],some .yes) ∧
    explanations .acceptance {special with scope:=.no} (late .no) =
      ([some .neither],some .no) ∧
    explanations .acceptance {special with scope:=.unknown} (late .no) =
      ([some .neither,some .compensation],some .unknown) ∧
    explanations .acceptance special (charge partialLoss) = ([some .neither],some .no) ∧
    explanations .acceptance special {late .no with awards:=[fine]} = ([some .neither],some .no) ∧
    (study .acceptance (some special) {late .no with awards:=[fine]} t).figures = some ⟨2,3,2,0⟩ ∧
    (study .acceptance (some special) (late .no) t).cases.map Pair.obligation = [.ended] := by
  repeat' first | apply And.intro | rfl

theorem boundaries :
    (study .acceptance (some terms) received ⟨5,5⟩).status = .premature ∧
    (study .acceptance none received t).status = .missingAssessment ∧
    (study .acceptance (some {terms with damages:=4}) received t).status = .mismatched ∧
    (study .acceptance (some terms) (file 2 false .yes) t).status = .outside ∧
    (study .acceptance (some terms) (late .conflict) t).status = .contradiction ∧
    (study .acceptance (some terms) {received with otherGround:=true} t).status = .otherGround ∧
    (study .acceptance (some terms) {received with decision:={received.decision with
      what:={received.decision.what with forEvent:=10}}} t).status = .malformed ∧
    (study .acceptance (some terms) (charge {loss with uid:=fine.uid}) t).status = .malformed ∧
    (study .acceptance (some terms) (charge {loss with time:=t}) t).status = .malformed := by
  repeat' first | apply And.intro | rfl

theorem foreign :
    explanations .acceptance special (charge {loss with what:={loss.what with payer:=19}}) =
      ([some .neither],some .no) ∧
    explanations .acceptance special (charge {loss with what:={loss.what with recipient:=9}}) =
      ([some .neither],some .no) ∧
    explanations .acceptance special (charge {loss with what:={loss.what with debt:=7}}) =
      ([some .neither],some .no) ∧
    explanations .acceptance special (charge {loss with time:=⟨5,7⟩}) =
      ([some .neither],some .no) ∧
    (study .acceptance (some special) {late .no with awards:=[{loss with time:=⟨5,1⟩},fine]} t).figures =
      some ⟨2,3,2,0⟩ := by
  repeat' first | apply And.intro | rfl
end Trials

end Dogma.Redress.Release.JointAnswer
