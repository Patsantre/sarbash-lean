import Dogma.InternalCopies
import Dogma.InternalTests
set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 16000
namespace Dogma.Assumption.Takeover.Internal.Tests
def dSheet : Agreement := ⟨paper,[⟨paper,2,joined⟩]⟩
def nSheet (p:=paper) (q:=paper) (d:=joined) : Agreement := ⟨p,[⟨q,3,d⟩]⟩
def bundle (xs : List Agreement) := add neutral xs
def sale (xs : List Agreement) (t:=Timing.byPayment) :=
  result (x 55) t (info (some 7) (bundle xs) 55) .part
def request (xs : List Agreement) :=
  invoice (some 7) .part (bundle xs) 55 48

theorem statements :
    sale [dSheet]=some (.claim 48) ∧
    sale [dSheet,nSheet]=some (.excluded .yes .no) ∧
    sale [nSheet,dSheet,dSheet]=some (.excluded .yes .no) ∧
    sale [both]=some (.excluded .yes .no) ∧
    sale [dSheet,nSheet {paper with version:=9}]=some (.claim 48) ∧
    sale [dSheet,nSheet paper {paper with version:=9}]=some (.claim 48) ∧
    sale [dSheet,nSheet {paper with asset:=.thing 24} {paper with asset:=.thing 24}]=some (.claim 48) ∧
    sale [dSheet,nSheet paper paper paid]=some (.excluded .yes .no) ∧
    sale [dSheet,nSheet paper paper paid] .beforePayment=some (.claim 48) ∧
    sale [dSheet,nSheet paper paper ⟨3,4⟩]=some (.claim 48) ∧
    request [dSheet]=some (.title (right .part 48) .missingTerm) ∧
    request [both]=some (.conditional (right .part 48) .excluded) ∧
    request [dSheet,nSheet]=some (.conditional (right .part 48) .excluded) ∧
    request [nSheet,dSheet]=some (.conditional (right .part 48) .excluded) ∧
    request [dSheet,nSheet {paper with number:=91}]=some (.title (right .part 48) .missingTerm) := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Takeover.Internal.Tests
