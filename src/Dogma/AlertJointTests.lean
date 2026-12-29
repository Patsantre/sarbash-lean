import Dogma.AlertJoint
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 20000
namespace Dogma.Personal.Alert.Arrangement.Joint.Tests
open VolumeCheck (Meaning)
open VolumeCheck.Trials (file test)
open Transfer.Inheritance.Trial (thin)
open Against (called lack)

def q := {called with units:=1}
def ask (m : Meaning) (k a : Nat) (v := View.byRequest) :=
  (read m thin (file k a) none .claim v q).map fun z => z.lostIssues.map Defect.id

theorem contrast :
    (offer thin (file 2 3) none .claim .byRequest q).map Report.lostIssues=some [lack] ∧
    test .nominal 2 3 1=none ∧ ask .nominal 2 3=none ∧ ask .secured 1 3=none ∧
    ask .nominal 2 3 (.byDefect .each)=none ∧
    ask .nominal 2 2=some [1] ∧ ask .secured 1 2=none ∧
    ask .nominal 2 1=some [1] ∧ ask .secured 1 1=some [1] ∧
    ask .secured 2 1=none ∧ ask .nominal 1 1=none ∧
    ask .secured 1 0=none ∧ test .nominal 2 2 1=some ⟨2,1,1,true⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Alert.Arrangement.Joint.Tests
