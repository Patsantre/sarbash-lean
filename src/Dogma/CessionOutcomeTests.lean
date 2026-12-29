import Dogma.CessionOutcomeLaw
import Dogma.CessionRevisit
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 22000
set_option synthInstance.maxSize 1200
namespace Dogma.Cession.Mail.Outcomes.Tests
open Cession.Trials (m)
open Cession.Mail.Trials (bare u changeOf payAt letter inbox endDay)
def series (p := 7) (n := 1) (uid := 31) :=
  [changeOf m,payAt 30 3 n 5 3,changeOf u,payAt uid p 23 7 2]
def mail (i : Nat) (j := 1) := inbox [letter m 3 5 i,letter u 6 7 j]
def sampleAt (i : Nat) (j := 1) (p := 7) (n := 1) :=
  Outcomes.inspect bare (mail i j) endDay (series p n)
def report (r : Answer) := r.variants.map fun v => v.map figures
def result (r : Answer) := (r.holder,r.toWhom,r.byNumber 30,r.byNumber 31,r.remaining)
def first := sampleAt 2
def both := sampleAt 3
def after := sampleAt 4

theorem commonTransfer :
    result first=(some 7,some 7,some 0,some 23,some 77) ∧
    result both=(some 7,some 7,none,some 23,none) ∧
    result after=(some 7,some 7,some 1,some 23,some 76) ∧
    first.strict.isSome=true ∧ both.strict=none ∧ after.strict.isSome=true ∧
    report both=[some (7,76,23,1,0),some (7,77,23,0,1)] ∧
    some (7,77,23,1,0) ∉ report both ∧
    both.byNumber 12=none ∧ both.byNumber 32=none ∧
    result (sampleAt 3 1 6)=(some 7,some 7,none,some 0,none) ∧
    result (sampleAt 3 2 7)=(some 7,some 7,none,some 23,none) := by
  repeat' first | apply And.intro | rfl | decide

def broken := sampleAt 3 1 7 100
def twoTies := sampleAt 3 2 6
def wrong := inbox [{letter m 3 5 3 with sent:=⟨5,4⟩},letter u 6 7 1]

theorem noCherryPicking :
    report broken=[none,some (7,77,23,0,100)] ∧
    result broken=(none,none,none,none,none) ∧
    twoTies.variants.length=4 ∧ result twoTies=(some 7,some 7,none,none,none) ∧
    (Outcomes.inspect bare (mail 3) endDay (series 7 1 30)).variants=[] ∧
    (Outcomes.inspect bare wrong endDay (series 7)).variants=[none] ∧
    result (Outcomes.inspect bare (mail 3) ⟨5,2⟩ (series 7))=(some 6,some 3,none,none,some 100) ∧
    result (Outcomes.inspect bare (mail 3) ⟨5,3⟩ (series 7))=(some 6,some 6,none,none,none) ∧
    result (Outcomes.inspect bare (mail 3) ⟨7,1⟩ (series 7))=(some 7,some 7,none,none,none) := by
  repeat' first | apply And.intro | rfl | decide

end Dogma.Cession.Mail.Outcomes.Tests
