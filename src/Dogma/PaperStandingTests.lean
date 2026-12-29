import Dogma.PaperStanding
import Dogma.PaperChallengeTests

set_option autoImplicit false
namespace Dogma.Receipt.Challenge.Standing.Trials
open Bilateral Bilateral.History Bilateral.History.Trial Challenge.Tests
def attempt (a : Proof) (i : Nat) :=
  let t : Moment := ⟨1,i⟩
  let b := dashboard primary [first.payment] paper found t (facts primary paper found t a)
  (b.1.openAmount,b.2,effective b.2)
def foreignProof : Proof := {p with author:=31,submitted:=⟨1,6⟩,decision:=some (⟨1,7⟩,.yes)}

theorem disagreement :
    attempt p 4=(40,.presumedEnded,true) ∧
    attempt p 5=(40,.rebutted,false) ∧
    attempt {p with decision:=some (⟨1,5⟩,.conflict)} 5=(40,.contested,true) ∧
    attempt {p with decision:=some (⟨1,5⟩,.no)} 5=(40,.presumedEnded,true) ∧
    attempt foreignProof 6=(40,.presumedEnded,true) ∧
    attempt foreignProof 7=(40,.rebutted,false) ∧
    attempt {foreignProof with decision:=some (⟨1,5⟩,.yes)} 7=(40,.presumedEnded,true) ∧
    attempt {foreignProof with deed:={paper with number:=7}} 7=(40,.presumedEnded,true) ∧
    (askAt 7 foreignProof).map Prod.snd=some .presumedEnded ∧
    (askAt 7 {foreignProof with author:=20}).map Prod.snd=some .rebutted := by
  repeat' first | apply And.intro | rfl
end Dogma.Receipt.Challenge.Standing.Trials
