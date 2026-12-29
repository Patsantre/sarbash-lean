import Dogma.TransferFiling
import Dogma.TransferMarkTrials
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 22000
namespace Dogma.Personal.Transfer.Prescription.Filing.Tests
open Trial (mark file)

def sue : Writ := ⟨2,0,7,⟨4,1⟩⟩
def other := {sue with key:=8}
def run (us : List Mark) (w := sue) (v:=Construction.law) (p:=2) :=
  answer v {file p with cut:=⟨8,3⟩} 8 0 4 w us
def own := (7,some 9,some 10)
def newRight := (8,(none : Option Nat),(none : Option Nat))
theorem noFreshTerm :
    run []=some (own,0,false) ∧ run [] other .substitute=some (newRight,2,true) ∧
    run [] other .substitute 1=none ∧ run [] sue .law 1=some (own,0,false) ∧
    run [] {sue with filed:=⟨3,7⟩}=some (own,0,true) ∧
    run [] {sue with filed:=⟨2,0⟩}=none ∧ run [] {sue with filed:=⟨2,1⟩}=none ∧
    run [] {sue with filed:=⟨2,2⟩}=some (own,0,true) ∧
    run [] {sue with byWhom:=1}=none ∧ run [] {sue with against:=1}=none ∧
    run [] other=none ∧ run [] sue .substitute=none := by
  repeat' first | apply And.intro | rfl

def later := {sue with filed:=⟨8,3⟩}
def a := mark 7
def b := mark 7 ⟨6,2⟩
def recognition (k : Nat) (ms : List Mark) :=
  answer .substitute {file 2 with cut:=⟨8,3⟩} k 0 4 ⟨2,0,k,⟨6,1⟩⟩ ms
theorem keys :
    recognition 100 [mark 100]=none ∧ recognition 100 []=none ∧
    recognition 7 [mark 7]=none ∧ recognition 9 [mark 9]=none ∧
    recognition 8 [mark 100]=some (newRight,2,false) ∧
    recognition 8 [mark 8]=some (newRight,3,true) := by
  repeat' first | apply And.intro | rfl

def daysAtSix (k : Key) (x : Option Mark) :=
  (report .substitute {file 2 with cut:=⟨6,1⟩} k 0 4 x).map fun r => r.2.2.2.2.2.2

theorem reports :
    daysAtSix 100 (some (mark 100))=none ∧ daysAtSix 100 none=none ∧
    daysAtSix 9 (some (mark 9))=none ∧ daysAtSix 7 none=none ∧
    daysAtSix 8 (some (mark 8))=some 1 ∧ daysAtSix 8 (some (mark 100))=some 0 ∧
    daysAtSix 8 none=some 0 := by
  repeat' first | apply And.intro | rfl

theorem intervals :
    run [a]=some (own,3,true) ∧ run [mark 8]=some (own,0,false) ∧
    run [mark 7 ⟨4,0⟩]=some (own,0,false) ∧
    run [{a with author:=2}]=some (own,0,false) ∧
    run [a,b] later=some (own,6,true) ∧ run [a] later=some (own,3,false) ∧
    run [b] later=some (own,0,false) ∧ run [b,a] later=none ∧
    run [a,a] later=none ∧ run [a,b]=some (own,3,true) ∧
    run [a,mark 7 ⟨4,1⟩]=none ∧
    run [a,mark 7 ⟨4,2⟩]=some (own,3,true) ∧
    run [a,mark 7 ⟨4,0⟩]=some (own,4,true) := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Transfer.Prescription.Filing.Tests
