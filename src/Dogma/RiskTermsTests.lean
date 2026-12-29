import Dogma.RiskTerms
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 16000
namespace Dogma.Indemnify.Measure.Tests
open Indemnify.Trials (court)
def blank := {court with rate:=.missing}
def written : Supplement := ⟨31,7,1,blank.agreed,link blank,.yes,⟨10,3,5⟩⟩
def cap := {court with rate:=.ceilingOnly 10}
def ask (a : Agreement) n (b := true) := quote .requireMethod a none n b
def paid (n : Nat) (b := false) (s := written) := quote .requireMethod blank (some s) n b
theorem forms :
    ask blank 10=none ∧ ask cap 20=none ∧
    quote .assumeActual cap none 20 true=some 10 ∧
    quote .assumeActual cap none 8 true=some 8 ∧
    quote .assumeActual cap none 8 false=none ∧
    quote .assumeActual cap none 10 false=some 10 ∧
    ask {court with rate:=.fixed 20} 1 false=some 20 ∧
    ask {court with rate:=.fixed 20} 0 false=none ∧
    ask {court with rate:=.fraction 5000 none} 5=none ∧
    ask {court with rate:=.fraction 5000 none} 6=some 3 ∧
    methodOf .requireMethod {court with rate:=.fraction 5000 none} none=
      some (.rate (.fraction 5000 none)) := by
  repeat' first | apply And.intro | rfl

theorem distant :
    paid 0 true=some 0 ∧ paid 1 true=some 3 ∧ paid 2 true=some 3 ∧
    paid 1=none ∧ paid 9=none ∧ paid 10=some 5 ∧ paid 11=some 5 ∧
    paid 9 false {written with steps:=⟨10,3,3⟩}=some 3 ∧
    paid 9 true {written with duty:=8}=none ∧
    paid 9 true {written with signature:={written.signature with recipient:=3}}=none ∧
    paid 9 true {written with accepted:=.unknown}=none ∧
    quote .requireMethod cap (some written) 10 true=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Indemnify.Measure.Tests
