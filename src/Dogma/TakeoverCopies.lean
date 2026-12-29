import Dogma.TakeoverCompoundTests
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Dogma.Assumption.Takeover.Voice.Tests
open Takeover.Tests (now late)
def known := {veto with established:=late}
def copy := {veto with sent:=late}
def consent := {known with intent:=.agree}
def inspect (xs : List Answer) (k:=late) :=
  answerAt xs late k .assent .cautious

theorem repeated :
    inspect [known]=some .retained ∧
    inspect [known,copy]=some .retained ∧
    inspect [copy,known]=some .retained ∧
    inspect [known,copy] afterProof=some .retained ∧
    inspect [known,{copy with delivered:=none}] afterProof=some .retained ∧
    inspect [known,agree]=some .uncertain ∧
    inspect [known,agree] afterProof=some .conflict ∧
    inspect [consent,agree]=some .released ∧
    inspect [consent,veto]=some .uncertain ∧
    inspect [consent,veto] afterProof=some .conflict ∧
    inspect [veto,copy]=some .uncertain ∧
    inspect [known,{agree with who:=2}]=some .retained ∧
    decideCase {act [known] late late with mail:=⟨[known],.unknown⟩}
      .signature .assent .cautious=some .uncertain := by
  repeat' first | apply And.intro | rfl

def compound (a : Answer) (same : Bool) :=
  let x := Compound.Tests.agreement true true [⟨known,true⟩,⟨a,same⟩]
  Compound.result {x with seen:=late} .signature .veto .context .releaseFirst
theorem together : compound copy true=some (.known [.secondary]) ∧
    compound agree true=some (.openAnswer .uncertain) ∧
    compound agree false=some (.known [.secondary]) ∧
    compound consent true=some (.openAnswer .conflict) := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Takeover.Voice.Tests
