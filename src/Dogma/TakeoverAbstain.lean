import Dogma.TakeoverResultTests
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Assumption.Takeover.Voice

theorem anyConduct (x : File) (h : x.text.clause=.release) :
    fits x.text=true ↔ x.text.subject.key=x.text.ref.debt ∧
      x.text.subject.deal=x.text.ref.contract ∧ x.text.subject.creditor=x.text.ref.creditor ∧
      x.text.subject.debtor=x.text.ref.original ∧ 0<x.text.subject.units := by
  simp [subject,Subject,h]

theorem confirmed (x u v f d) (a : Valid x u d) (j : judge x u d=.refused) :
    (decideCase x u v f=some .retained ∨ decideCase x u v f=some .solidary) ∧
    (∀ p,p=x.text.ref.creditor ∨ p=x.text.ref.incoming →
       ∃ y∈x.signed,y.text=x.text ∧ y.time.through d=true ∧ y.who=p) := by
  have w := (review ..).mpr ⟨a,j⟩
  refine ⟨?_,(binding _ _ _ _ w).2.1⟩
  cases f <;> simp [decideCase,w,outcome]

namespace Tests
open Takeover.Tests (now late early)
def secret := {fixed with subject:={fixed.subject with
  conduct:=.abstain,object:=.information 13,units:=1}}
def refuse := {veto with text:=secret}
def move (xs : List Answer) := act xs late afterProof secret
def two : Compound.Record :=
  ⟨secret,.originalParties,[⟨⟨secret,1,early⟩,true⟩,⟨⟨secret,2,now⟩,true⟩],
    [⟨refuse,true⟩],.yes,late,afterProof⟩

theorem prohibited :
    formed (move [refuse])=some now ∧ judge (move [refuse]) .signature now=.refused ∧
    checkFile (move [refuse])=some .solidary ∧
    decideCase (move [refuse]) .effect .assent .cautious=some .retained ∧
    checkFile (move [])=some .released ∧ checkFile (move [veto])=some .released ∧
    checkFile (move [{refuse with who:=2}])=some .released ∧
    checkFile (move [{refuse with text:={secret with subject:={secret.subject with
      object:=.information 14}}}])=some .released ∧
    checkFile {move [refuse] with signed:=Takeover.Tests.sign fixed now}=none ∧
    checkFile {move [refuse] with cut:=now}=some .released ∧
    Compound.result two .signature .veto .context .releaseFirst=some (.known [.secondary]) := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Assumption.Takeover.Voice
