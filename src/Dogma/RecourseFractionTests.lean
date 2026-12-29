import Dogma.RecourseFraction
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Plural.ShareBack.Fraction.Tests
open Pair Trials
def sample : Entry := ⟨loan,10,issue,paid,.yes,.ordinary⟩
def tiny := {sample with b:=charge 1 0, steps:=[wire 1 10 20 1]}
def ninety := {sample with b:={Passive.Trials.flat with file:={Passive.Trials.flat.file with face:=99}}, steps:=[wire 1 10 20 99]}
theorem book :
    initial sample 10=none ∧ initial sample 11=some ⟨1200,3⟩ ∧
    initial sample 12=some ⟨1200,3⟩ ∧ initial sample 20=none ∧
    (totalBack sample).integer=some 800 ∧ integerTable sample=some (.costs [(11,400),(12,400)]) ∧
    initial {sample with steps:=[wire 1 10 20 1201]} 11=some ⟨1200,3⟩ ∧
    initial tiny 11=some ⟨1,3⟩ ∧ initial tiny 12=some ⟨1,3⟩ ∧
    totalBack tiny=⟨2,3⟩ ∧ integerTable tiny=none ∧
    initial ninety 11=some ⟨99,2⟩ ∧ integerTable ninety=none := by decide

theorem stop :
    initial {sample with expense:=.unknown} 11=none ∧
    initial {sample with t:=⟨2,1⟩} 11=none ∧
    initial {sample with terms:=.unknown} 11=none ∧
    initial {sample with terms:=Trials.next} 11=some ⟨1200,3⟩ ∧
    initial {sample with terms:=Trials.next,t:=⟨2,5⟩} 11=none ∧
    integerTable {sample with terms:=Trials.next,t:=⟨2,5⟩}=some (.costs [(11,310),(12,290)]) ∧
    initial {sample with steps:=[wire 1 10 20 1000,wire 2 11 20 200]} 11=none ∧
    initial {sample with steps:=[wire 1 10 20 1000,wire 2 10 21 200]} 11=none := by decide
end Dogma.Plural.ShareBack.Fraction.Tests
