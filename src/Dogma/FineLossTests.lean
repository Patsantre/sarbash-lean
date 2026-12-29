import Dogma.FineLoss
import Dogma.FineReductionTests
set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 22000000
namespace Dogma.Forfeit.Court.Bench.Compensate.Tests
open Redress.Fault.Trials (day harm)
open Law.File.Fine.Tests (unknown)
open Bench.Tests (suit proof noneFiled)
def damage : Redress.Loss := {harm with atTime:=day 5,units:=4}
def trial : Case := ⟨suit,proof,damage,day 6⟩
def see (a : Case) (n : Nat) (xs : List (Item Delivery) := []) :=
  post text .preserve a n (day 9) xs
def pay (i k n : Nat) : Item Delivery := ⟨i,4,⟨8,i⟩,⟨k,2,3,.money 1,n⟩⟩
def x := pay 101 90 3
def y := pay 102 8 1
def reduced := {trial with loss:={damage with units:=3}}
def gap := {trial with claim:={suit with page:=unknown}}
def rejects (l : Redress.Loss) := see {trial with loss:=l} 3

theorem twoRulings :
    see trial 5=some ⟨5,0,5,0,0⟩ ∧ see trial 3=some ⟨3,1,3,1,0⟩ ∧
    see reduced 5=some ⟨5,0,5,0,0⟩ ∧ see reduced 3=some ⟨3,0,3,0,0⟩ ∧
    see {trial with evidence:=noneFiled} 3=none ∧
    see {trial with evidence:=noneFiled} 5=some ⟨5,0,5,0,0⟩ ∧
    see gap 5=none ∧ (assess gap).map Bond.units=some 4 ∧
    see {trial with known:=⟨7,1⟩} 5=none := by
  repeat' first | apply And.intro | rfl

theorem substitution :
    rejects {damage with linked:=false}=none ∧ rejects {damage with id:=90}=none ∧
    rejects {damage with deal:=5}=none ∧ rejects {damage with obligation:=8}=none ∧
    rejects {damage with victim:=4}=none ∧ rejects {damage with responsibleFor:=4}=none ∧
    rejects {damage with currency:=2}=none ∧ rejects {damage with atTime:=day 3}=none := by
  repeat' first | apply And.intro | rfl

theorem receipts :
    see trial 3 [x]=some ⟨3,1,0,1,0⟩ ∧ see trial 3 [x,y]=some ⟨3,1,0,0,0⟩ ∧
    see trial 3 [x,{y with what:={y.what with recipient:=4}}]=some ⟨3,1,0,1,0⟩ ∧
    see trial 3 [x,x]=none ∧ see trial 3 [y,x]=none ∧
    see trial 3 [x,{y with time:=day 10}]=some ⟨3,1,0,1,0⟩ ∧
    see trial 3 [{x with time:=day 7}]=none ∧
    see trial 3 [x,pay 102 8 2]=some ⟨3,1,0,0,1⟩ := by
  repeat' first | apply And.intro | rfl
def byTitle (xs) := postWith .designated text .preserve trial 3 (day 9) xs
theorem excess :
    see trial 3 [pay 101 90 4]=some ⟨3,1,0,0,0⟩ ∧
    byTitle [pay 101 90 4]=some ⟨3,1,0,1,1⟩ ∧
    see trial 3 [pay 101 8 2]=some ⟨3,1,2,0,0⟩ ∧
    byTitle [pay 101 8 2]=some ⟨3,1,3,0,1⟩ ∧
    byTitle [x,y]=see trial 3 [x,y] ∧
    byTitle [x,x]=none ∧
    byTitle [{x with time:=day 7}]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Forfeit.Court.Bench.Compensate.Tests
