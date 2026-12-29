import Dogma.FutureLive
set_option autoImplicit false
set_option maxHeartbeats 8700000
set_option maxRecDepth 34000
set_option synthInstance.maxSize 4900
namespace Dogma.Cession.Prospect.Named.General.Sums.Tests
open Prospect.Trials (injury ex)
def live (w : Clause) := {w with circle:=.live}
def paid (n:=63) := statement 6 n
def catalogue := agreed 63 true .nominal
def twoDebits := file [coin 6 63,also 7 19,{ex 9 5 with uid:=89}] [other]
def completeBefore (amt : Nat) :=
  file [coin 5 amt,also 7 12] [{other with born:=⟨11,4⟩}]

theorem openBalance :
    go face paid=none ∧
    go (live face) paid=here ∧
    go (live face) (paid 62)=none ∧
    go (live face) (paid 64)=here ∧
    go (live face) {paid with complete:=false}=none ∧
    go (live face) {paid with claims:=[injury]}=none ∧
    go (live face) (atTransfer 63)=none ∧
    go (live face) (file [ex 7 63])=none ∧
    go (live net) paid=here ∧
    go (live face) (file [coin 6 63,{also 7 12 with uid:=(coin 6 63).uid}] [other])=none ∧
    go (live face) (file [{coin 6 63 with what:={ (coin 6 63).what with giver:=2}},also 7 12] [other])=none := by
  repeat' first | apply And.intro | rfl

theorem completeBook :
    existing catalogue twoDebits injury 23=none ∧
    existing (live catalogue) twoDebits injury 23=some (6,10,23,16) ∧
    existing (live catalogue) (paid 62)=none ∧
    existing (live catalogue) (paid 63)=some (6,10,51,0) ∧
    go (live (clause 63 .nominal true)) paid=none ∧
    go (live (clause 63 .nominal true)) (completeBefore 63)=here ∧
    go (live (clause 63 .nominal true)) (completeBefore 62)=none ∧
    go (live testBirth) paid=here ∧
    go (live face) (file [also 7 12,coin 8 63] [other])=none ∧
    go (live face) (file [also 7 12,coin 9 63] [other])=none ∧
    go (live face) (file [coin 6 63,also 7 12] [other,other])=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Prospect.Named.General.Sums.Tests
