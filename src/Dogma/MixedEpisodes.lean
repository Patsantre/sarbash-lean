import Dogma.MixedAward
set_option autoImplicit false
namespace Dogma.Redress.Shared

theorem leftPositive (v a t d z) (h : judgment v a t d=some (.decided z))
    (m : splitPower v (Fault.standard .business a.file.facts a.file.breach.event==Fault.Standard.risk)
        a.facts a.contribution=.must) :
    0<d.left ∧ d.left<d.amount ∧ z.unpaid=d.left-a.paid := by
  obtain ⟨_,_,_,b,_,_,r,h',rfl⟩ := (decision ..).mp h
  obtain ⟨u,w⟩ := h'.2.2 m
  exact ⟨u,r.symm ▸ w,rfl⟩


theorem finerScale (b n d : Nat) (base : 0<b) (pos : 0<n) (part : n<d) :
    apportioned ⟨n,d⟩ (b*d)=some (b*(d-n)) ∧
      Valid .must (b*d) 0 (b*(d-n)) := by
  have u := Nat.mul_pos base pos
  have w := Nat.mul_lt_mul_of_pos_left part base
  constructor
  · rw [share]
    refine ⟨b*n, by dsimp; omega, Nat.mul_right_comm _ _ _,u,w,?_⟩
    rw [Nat.mul_sub_left_distrib]; omega
  simp [Valid,Nat.mul_sub_left_distrib]; omega

namespace EpisodesTest
open Trials
open Fault.Trials (day)

def bothActs : Facts := {theft with grewThroughCreditor:=true,blame:=.unknown}
def hearing (b paid : Nat) (c : Episodes) : Case :=
  let x := base false false paid
  {x with file:={x.file with grade:=some (day 5,.simple)},loss:={x.loss with units:=b}, facts:=bothActs,growth:=.unknown,omission:=.no,contribution:=c}
def rule (b left paid : Nat) (c : Episodes) :=
  judgment context (hearing b paid c) (day 7) ⟨b,left,day 6⟩
theorem distinct :
    alternatives context false bothActs .unknown .no=[.neither,.may,.must,.must] ∧
    alternatives context false bothActs .yes .no=[.may,.must] ∧
    alternatives context false bothActs .conflict .no=[] ∧
    options context false bothActs=[.neither,.must] ∧
    splitPower faultOnly false omitted ⟨false,false,true⟩=.may ∧
    splitPower faultOnly false omitted ⟨false,true,false⟩=.neither ∧
    splitPower context false omitted ⟨false,true,false⟩=.may ∧
    rule 8 8 0 ⟨false,false,false⟩=some (.decided ⟨0,8,0⟩) ∧
    rule 8 6 0 ⟨false,false,false⟩=some .inconsistent ∧
    rule 8 8 0 ⟨false,true,false⟩=some (.decided ⟨0,8,0⟩) ∧
    rule 8 6 0 ⟨false,true,false⟩=some (.decided ⟨2,6,0⟩) ∧
    rule 8 8 0 ⟨true,true,false⟩=some .inconsistent ∧
    rule 8 6 0 ⟨true,true,true⟩=none := by
  repeat' first | apply And.intro | rfl
theorem shares :
    rule 8 0 0 ⟨true,false,false⟩=some .inconsistent ∧
    rule 8 8 0 ⟨true,false,false⟩=some .inconsistent ∧
    rule 8 6 6 ⟨true,false,false⟩=some (.decided ⟨2,0,0⟩) ∧
    rule 1 0 0 ⟨true,false,false⟩=some .finer ∧
    rule 1 1 0 ⟨true,false,false⟩=some .finer ∧
    rule 1 150 0 ⟨true,false,false⟩=some .inconsistent ∧
    rule 3 2 0 ⟨true,false,false⟩=some (.decided ⟨1,2,0⟩) ∧
    rule 3 1 0 ⟨true,false,false⟩=some (.decided ⟨2,1,0⟩) := by
  repeat' first | apply And.intro | rfl
end EpisodesTest
end Dogma.Redress.Shared
