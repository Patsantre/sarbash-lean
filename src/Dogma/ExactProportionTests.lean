import Dogma.ExactProportion
import Dogma.LastTrials
set_option autoImplicit false
namespace Dogma.Destination.Quota.Tests
def a := debt 7 100 1 (some 5)
def b := debt 8 200 2 (some 5)
def test (n : Nat) (es := [a,b]) (r : Rule := {}) :=
  selected .connected r (paid n) es .absent usual

theorem fraction :
    test 90=some ⟨.equalTerms,300,[⟨a,9000⟩,⟨b,18000⟩],0⟩ ∧
    amounts (best [a,b] {} usual 90)=(30,60,0,0,none) ∧
    test 91=some ⟨.equalTerms,300,[⟨a,9100⟩,⟨b,18200⟩],0⟩ ∧
    test 91 [b,a]=some ⟨.equalTerms,300,[⟨b,18200⟩,⟨a,9100⟩],0⟩ ∧
    amounts (best [a,b] {} usual 91)=(0,0,0,91,some .fraction) ∧
    9100*3=91*300 ∧ 18200*3=182*300 ∧
    test 91 [a,b,later]=none ∧
    test 91 [a,b,later] extended=test 91 ∧
    test 91 tiedBirth=some ⟨.equalBirth,300,top 91 tiedBirth,0⟩ ∧
    test 91 tiedBirth {birthTie:=false}=none ∧
    test 300=none := by
  repeat' first | apply And.intro | rfl

theorem reading :
    selected .connected {} (paid 91) [a,b] (named 7) Last.Trials.law=
      some ⟨.appointed,100,[⟨a,9100⟩],0⟩ ∧
    selected .exceptionOnly {} (paid 91) [a,b] (named 7) Last.Trials.law=none ∧
    selected .separate {} (paid 91) [a,b] (named 7) Last.Trials.law=
      some ⟨.isolatedTie,300,[⟨a,9100⟩,⟨b,18200⟩],0⟩ ∧
    test 91 [{a with secured:=true},b]=some ⟨.unsecured,200,[⟨b,18200⟩],0⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.Destination.Quota.Tests
