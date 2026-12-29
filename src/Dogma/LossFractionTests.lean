import Dogma.LossFractionTable
import Dogma.RecourseFractionTests
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Plural.ShareBack.Fraction.Risk.Check
open Fraction.Tests (sample tiny ninety)
open ShareBack.Trials (projected)
open Pair (wire)
def gone (x : Nat) : Failure := ⟨12,x,true⟩

theorem risks :
    burden sample (gone 0) 10=some ⟨1200,2⟩ ∧
    claim sample (gone 0) 10=none ∧ claim sample (gone 0) 12=none ∧
    claim sample (gone 0) 11=some ⟨1200,2⟩ ∧
    (extra sample (gone 0)).integer=some 200 ∧
    claim sample (gone 100) 11=some ⟨1100,2⟩ ∧
    (claim sample (gone 100) 11).bind Ratio.integer=some 550 ∧
    projected [wire 4 11 10 100,wire 5 12 10 100]=some (300,300,150,550,⟨100,450,0⟩) ∧
    claim sample (gone 399) 11=some ⟨801,2⟩ ∧
    extra sample (gone 399)=⟨3,6⟩ ∧
    projected [wire 4 12 10 399]=none ∧
    claim sample (gone 400) 11=some ⟨800,2⟩ ∧
    claim sample (gone 401) 11=none ∧
    claim sample ⟨12,0,false⟩ 11=none ∧
    claim sample ⟨10,0,true⟩ 11=none ∧
    claim sample ⟨17,0,true⟩ 11=none ∧
    claim {sample with terms:=ShareBack.Trials.next} (gone 0) 11=none := by
  repeat' first | apply And.intro | rfl

theorem fractions :
    initial tiny 11=some ⟨1,3⟩ ∧ claim tiny (gone 0) 11=some ⟨1,2⟩ ∧
    extra tiny (gone 0)=⟨1,6⟩ ∧
    burden ninety ⟨11,0,true⟩ 10=some ⟨99,1⟩ ∧
    claim ninety ⟨11,0,true⟩ 10=none ∧
    claim ninety ⟨11,0,true⟩ 11=none ∧
    burden ninety ⟨11,49,true⟩ 10=some ⟨50,1⟩ ∧
    burden ninety ⟨11,50,true⟩ 10=none := by decide



def bothWays (x : Nat) := do
  let q ← initial sample 11
  let u ← q.integer
  let r ← claim sample (gone x) 11
  let v ← r.integer
  let t := sample.b.file.face-x
  return ((t-u,u,x),(t-v,v,x))

theorem contrast :
    bothWays 0=some ((800,400,0),(600,600,0)) ∧
    bothWays 100=some ((700,400,100),(550,550,100)) ∧
    bothWays 400=some ((400,400,400),(400,400,400)) ∧ bothWays 399=none := by decide
end Dogma.Plural.ShareBack.Fraction.Risk.Check
