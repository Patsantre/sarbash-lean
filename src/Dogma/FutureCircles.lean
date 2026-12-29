import Dogma.ExistingSumTests
set_option autoImplicit false
set_option maxHeartbeats 7600000
set_option maxRecDepth 28000
set_option synthInstance.maxSize 4500
namespace Dogma.Cession.Prospect.Named.General.Sums
theorem chosenTwice (w j x cut seen ok f n u) (h : run w j x cut seen ok f n=some u) :
    FitsDescription w (earlierCash w j) x seen ∧ FitsDescription w j x seen ∧
    (w.scope=.future → w.terms.agreed.earlier x.born=true) ∧
    (w.scope=.existing → x.born.earlier w.terms.agreed=true) := by
  obtain ⟨_,⟨_,_,_,_,_,p,_,_,⟨_,b⟩,a⟩,_⟩ := (run_iff ..).mp h
  exact ⟨b,a,((inScope ..).mp p).2.2⟩

theorem titleIndependent (w j x seen) (v : w.meaning=.nominal) (range : w.circle=.original) :
    FitsDescription w (earlierCash w j) x seen ↔ FitsDescription w j x seen := by
  have eq : showAs w (earlierCash w j)=showAs w j := by
    funext y
    simp [showAs,v]
  simp only [FitsDescription,originalNames _ _ range,eq]
  rfl

theorem noTransferTie (w j x cut seen ok f n u) (h : run w j x cut seen ok f n=some u)
    (p) (m : p∈j.cash) (addr : (p.deal,p.what.forKey)=pair x) : p.time≠u.acquired.date := by
  obtain ⟨_,g,_⟩ := carried _ _ _ _ _ _ _ _ _ _ _ _ _ _ ((run_iff ..).mp h).2.2
  intro d
  exact (g.2.2.2.2.2.2 p ((related ..).mpr ⟨m,by simp [d,Moment.through],addr⟩)).2.1 d

namespace Tests
open Prospect.Trials (injury ex wait8)
open Named.Tests (name matchIn)
def future := {prior with terms:={wait8 with agreed:=⟨11,5⟩}}
def union := {future with scope:=.both}
def twoSpheres := file [] [matchIn 18 4]
def testBirth := {clause 63 .nominal true with wording:={name with quantity:=some 63,deal:=some 17}}
def coin (p n : Nat) := {alt n with time:=⟨11,p⟩}
def statement (p n : Nat) (a:=63) := file [coin p n,also 7 12] [other a]
def atTransfer (n : Nat) (v:=63) := file [also 7 12,coin 8 n] [other v]

def beforeFive (p : Nat) :=
  file [coin p 12,also 7 12] [{other with born:=⟨11,4⟩}]

theorem groups :
    go testBirth (beforeFive 5)=here ∧ go testBirth (beforeFive 6)=here ∧
    go future twoSpheres=some (17,63,0) ∧ go union twoSpheres=none ∧
    go {future with scope:=.existing} twoSpheres=none ∧
    go testBirth (statement 5 1 51)=none ∧
    go testBirth (statement 6 1)=here ∧ go testBirth (statement 6 12 51)=here ∧
    go (clause 63 .nominal true) (statement 6 12 51)=here ∧
    go net (atTransfer 12)=none ∧ go net (atTransfer 1)=here ∧
    go net (atTransfer 1 51)=none ∧ go by17 (atTransfer 12)=here ∧
    go by17 (file [ex 8 12])=none ∧
    existing {endDate 51 with scope:=.existing} (file [ex 7 12] [extra])=some (6,10,51,0) := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Cession.Prospect.Named.General.Sums
