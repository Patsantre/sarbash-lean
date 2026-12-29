import Dogma.EarnestRecovery
import Dogma.EarnestDocumentTests
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Dogma.Earnest.Right.Example
open Paper.Example (basket one)

def seller : Incident := ⟨4,7,2,true,⟨8,3⟩,15⟩
def buyer := {seller with liable:=1}
def cut : Moment := ⟨9,1⟩
def ask (b : Incident) := rights basket b cut cut
def y : Account := ⟨2,1,⟨10,0,10⟩,5,2,1⟩
def kept : Account := ⟨1,2,⟨0,10,0⟩,5,2,1⟩

theorem cause :
    ask seller=some y ∧ ask buyer=some kept ∧
    ask {seller with liable:=11}=none ∧
    ask {seller with contract:=6}=none ∧
    ask {seller with failed:=false}=none ∧
    ask {seller with established:=⟨8,2⟩}=none ∧
    rights basket seller ⟨8,2⟩ cut=none ∧
    rights basket seller ⟨8,3⟩ cut=some y ∧
    rights one seller cut cut=none ∧
    ask {seller with damages:=9}=some {y with extra:=0} ∧
    ask {seller with damages:=10}=some {y with extra:=0} ∧
    ask {seller with damages:=11}=some {y with extra:=1} ∧
    ask {seller with damages:=25}=some {y with extra:=15} := by
  repeat' first | apply And.intro | rfl

def part (i v : Nat) : Item Wire :=
  ⟨i,7,⟨8,3+i⟩,⟨4,2,1,v,true,true⟩⟩
def a := part 1 12
def c := part 2 8
def run (xs : History) := outcome basket seller cut cut xs

theorem paid :
    outcome basket buyer cut cut []=some ⟨kept,0,0⟩ ∧
    run []=some ⟨y,0,20⟩ ∧
    run [a]=some ⟨y,12,8⟩ ∧
    run [a,c]=some ⟨y,20,0⟩ ∧
    run [a,part 2 9]=none ∧
    run [a,{c with uid:=a.uid}]=none ∧
    run [a,{c with time:=a.time}]=none ∧
    run [a,{c with what:={c.what with relevant:=false}}]=some ⟨y,12,8⟩ ∧
    run [a,{c with what:={c.what with incident:=5}}]=some ⟨y,12,8⟩ ∧
    run [a,{c with what:={c.what with received:=false}}]=some ⟨y,12,8⟩ ∧
    run [a,{c with what:={c.what with receiver:=3}}]=some ⟨y,12,8⟩ ∧
    outcome basket seller ⟨8,4⟩ cut [a,c]=some ⟨y,12,8⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Earnest.Right.Example
