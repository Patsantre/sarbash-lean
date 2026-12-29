import Dogma.CessionOwnCost
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 10000
namespace Dogma.Cession.Defence.Failure.Tests
open Mail.Trials (inbox changeOf letter payAt endDay u)
open Cession.Trials (m)
open Defence.Trials (right)
open Redress
def block : Act := ⟨m,⟨5,4⟩,⟨6,1⟩,true,true,true⟩
def found (k : Evidence) (cut : Option Moment := some ⟨9,1⟩) : Cooperate.Defence :=
  ⟨⟨⟨8,1⟩,k⟩,[],cut⟩
def harm : Loss := ⟨38,17,7,2,6,⟨5,5⟩,true,1,9⟩
def move := changeOf m
def sent := letter m 3 5 3
def run (a : Act) (d := found .no) (l := harm) (es := [move]) (v := Start.informed) :=
  (issue v right (inbox [sent]) es a endDay d l).map
    fun z => (z.creditor,z.debtor,z.units,z.source)
def expected := some (2,6,9,7)
def beforeLetter := {block with whenDue:=⟨5,2⟩}
def earlier (n : Nat) := payAt 17 6 n 5 2
def effect (d : Cooperate.Defence) := do
  let s ← Mail.review right (inbox [sent]) block.whenDue [move]
  if supports .informed s (inbox [sent]) block then
    let c := calendar s block
    some (ForcedUse.sanction c 0 block.whenDue true,
          ForcedUse.use .impossible c 0 block.whenDue,
          run block d)
  else none

theorem different :
    effect (found .no)=some (false,false,expected) ∧
    effect (found .yes)=some (false,false,none) ∧
    effect (found .unknown none)=some (false,false,none) ∧
    effect (found .unknown)=some (false,false,expected) ∧
    run beforeLetter=none ∧ run beforeLetter (found .no) harm [move] .acquired=expected ∧
    run block (found .no) harm [move,changeOf u]=expected ∧
    run block (found .no) harm [move,earlier 40]=expected ∧
    run block (found .no) harm [move,earlier 100]=none := by
  repeat' first | apply And.intro | rfl

theorem own :
    run block (found .no) {harm with responsibleFor:=3}=none ∧
    run block (found .no) {harm with victim:=3}=none ∧
    run block (found .no) {harm with linked:=false}=none ∧
    run block (found .no) {harm with atTime:=⟨5,3⟩}=none ∧
    run block (found .no) {harm with obligation:=8}=none ∧
    run {block with move:=u}=none ∧ run {block with ready:=false}=none ∧
    run {block with necessary:=false}=none ∧ run {block with noAlternative:=false}=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Defence.Failure.Tests
