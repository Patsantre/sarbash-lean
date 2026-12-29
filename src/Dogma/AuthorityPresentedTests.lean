import Dogma.AuthorityConduct
import Dogma.AuthorityRangesTests
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
namespace Dogma.Verification.CitizenWait.Share.Ranges.Presented.Tests
open Examples (file pay eight)
open Ranges.Tests (split waiting ended pre)

def grant (start : Nat) : Paper :=
  ⟨(file false).g,[some ⟨0,60⟩,some ⟨start,100⟩],.yes⟩
def reply (p : Paper) (n : Nat) (t := eight) :=
  read p split true (file false) (pay 60) [] n true t
def act (n : Nat) (t := eight) : Conduct :=
  ⟨35,(file false).p.bond,3,n,t,true,true⟩
def protectedHere (p : Paper) (n : Nat) (cs : List Conduct) (t := eight) :=
  held p split true (file false) (pay 60) [] n true t cs

theorem presented :
    reply (grant 60) 60 pre = some waiting ∧
    reply (grant 61) 60 pre = none ∧
    reply (grant 60) 60 = some ended ∧
    reply (grant 61) 60 = none ∧
    reply (grant 61) 69 = some ended ∧
    reply (grant 61) 79 = some waiting ∧
    reply (grant 61) 80 = some ended ∧
    reply {grant 61 with terms:=[some ⟨0,59⟩,some ⟨61,100⟩]} 79 = none ∧
    reply {grant 61 with grant:={(file false).g with document:=36}} 79 = none ∧
    reply {grant 61 with terms:=[some ⟨0,60⟩,none]} 79 = none ∧
    reply {grant 61 with divisible:=.unknown} 79 = none := by
  repeat' first | apply And.intro | rfl

theorem withheld :
    protectedHere (grant 61) 79 [act 79] = some true ∧
    protectedHere (grant 61) 79 [] = none ∧
    protectedHere (grant 61) 79 [act 69] = none ∧
    protectedHere (grant 61) 79 [act 79 ⟨8,1⟩] = none ∧
    protectedHere (grant 61) 79 [{act 79 with document:=36}] = none ∧
    protectedHere (grant 61) 79 [{act 79 with awaitingProof:=false}] = none ∧
    protectedHere (grant 61) 60 [act 60] = none ∧
    protectedHere (grant 61) 69 [act 69] = some false ∧
    protectedHere (grant 61) 69 [act 69 pre] pre = some true ∧
    protectedHere (grant 61) 80 [act 80] = some false := by
  repeat' first | apply And.intro | rfl

def personal := {file false with p:={(file false).p with handedByPrincipal:=true}}
def named := {file false with p:={(file false).p with agreementNames:=[3]}}

theorem unnecessary :
    read (grant 60) split true personal (pay 60) [] 79 true pre = some ended ∧
    read (grant 60) split true named (pay 60) [] 79 true pre = some ended ∧
    held (grant 60) split true personal (pay 60) [] 79 true pre [act 79 pre] = some false ∧
    held (grant 60) split true named (pay 60) [] 79 true pre [act 79 pre] = some false := by
  repeat' first | apply And.intro | rfl

end Dogma.Verification.CitizenWait.Share.Ranges.Presented.Tests
