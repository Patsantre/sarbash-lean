import Dogma.MixedDecision
import Dogma.MixedPowersTests
set_option autoImplicit false
set_option maxHeartbeats 5200000
namespace Dogma.Redress.Shared.Division.Tests
open Shared.Trials (context theft)
open Fault.Trials (day)
def one : Episodes := ⟨true,false,false⟩
def nothing : Episodes := ⟨false,false,false⟩
def every : Episodes := ⟨true,true,true⟩
def quarter : Limits := ⟨some ⟨1,4⟩,none⟩
def allActions := issue both .yes .yes
def amounts (n d : Nat) := alone context q ⟨some ⟨n,d⟩,none⟩ one shared

theorem shares :
    alone context q openLimits one shared=[1,2,3,4,5,6,7] ∧
    amounts 1 4=[6] ∧ amounts 1 2=[4] ∧ amounts 1 3=[] ∧
    amounts 0 8=[] ∧ amounts 1 0=[] ∧ amounts 8 8=[] ∧
    apportioned ⟨1,3⟩ (8*3)=some 16 ∧
    verdict context q quarter (only 2)=[(one,shared)] ∧
    verdict context q quarter (only 4)=[] ∧
    verdict context q openLimits (only 0)=[] ∧
    verdict context q openLimits (only 8)=[] ∧
    verdict context (issue {theft with blame:=.no} .no .no) openLimits (only 0)=[(nothing,clear)] ∧
    verdict context (issue {theft with blame:=.no} .no .no) openLimits (only 1)=[] := by
  repeat' first | apply And.intro | rfl

def get (x : Hearing) (z : Limits) (c : Cut) (paid : Nat) :=
  (verdict context x z c).map fun y =>
    (y.1,y.2,removed c,judgment context (oldCase x y.1 c paid) (day 8) (order x c))
def allPowers : Powers := ⟨.must,true,true⟩
def allAt (c : Cut) (paid:=1) (z:=quarter) := get allActions z c paid

theorem overlap :
    allAt ⟨2,3,1,2,1⟩=[(every,allPowers,5,some (.decided ⟨3,2,0⟩))] ∧
    allAt ⟨2,3,1,2,2⟩=[(every,allPowers,4,some (.decided ⟨2,3,0⟩))] ∧
    allAt ⟨2,3,1,2,0⟩=[(every,allPowers,6,some (.decided ⟨4,1,0⟩))] ∧
    allAt ⟨2,3,0,2,0⟩=[(every,allPowers,7,some (.decided ⟨5,0,0⟩))] ∧
    allAt ⟨2,3,3,2,1⟩=[] ∧ allAt ⟨2,3,1,2,3⟩=[] ∧
    allAt ⟨2,3,1,5,5⟩=[] ∧ allAt ⟨2,3,0,3,0⟩=[] ∧
    allAt ⟨2,3,1,2,1⟩ 7=[(every,allPowers,5,some (.decided ⟨3,0,4⟩))] ∧
    allAt ⟨2,3,1,2,1⟩ 0 {quarter with avoidable:=some 2}=[] ∧
    allAt ⟨2,3,1,2,1⟩ 0 {quarter with avoidable:=some 3}=
      [(every,allPowers,5,some (.decided ⟨3,3,0⟩))] := by
  repeat' first | apply And.intro | rfl

theorem finer (b n d : Nat) (h : 0<b) (p : 0<n) (k : n<d) :
    applicable shared ⟨some ⟨n,d⟩,none⟩ (b*d) (only (b*n))=true ∧
    remainder (b*d) (only (b*n))=b*(d-n) := by
  rw [standalone shared _ _ _ rfl]
  have y := Nat.mul_pos h p
  have w := Nat.mul_lt_mul_of_pos_left k h
  refine ⟨⟨y,w,?_⟩,?_⟩
  · rintro s u _
    cases u
    exact ⟨by dsimp;omega,Nat.mul_right_comm _ _ _⟩
  simp [remainder,removed,covered,only,Nat.mul_sub_left_distrib]
end Dogma.Redress.Shared.Division.Tests
