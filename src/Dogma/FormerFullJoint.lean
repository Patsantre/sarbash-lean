import Dogma.FormerFullTests


set_option autoImplicit false
namespace Dogma.Cession.Mail.WithoutLetter.Common.FormerFull
open Outcomes Original Bank.Remainder

def joint (q : Case) : Option (Nat × Common.Reply) := do
  let m ← check q
  let d ← decideCase q
  if lower q m = upper q m then some (lower q m,d) else none

theorem both_iff (q n d) :
    joint q=some (n,d) ↔ (∃ m, Facts q m) ∧ common q Version.amount=some n ∧ read q=some d := by
  cases h : check q with
  | none =>
    have k : ¬∃ m, Facts q m := fun ⟨m,u⟩ => by
      have := (check_iff ..).mpr u
      simp [h] at this
    simp [joint,h,k]
  | some m =>
    have f := (check_iff ..).mp h
    have ok : ∃ m, Facts q m := ⟨m,f⟩
    rw [exact_iff f,and_iff_right ok]
    cases e : read q <;> by_cases r : lower q m=upper q m <;>
      simp [joint,decideCase_eq,h,e,r,and_assoc]
    all_goals intro u v _; exact r (u.trans v.symm)

theorem joint_iff (q n d) :
    joint q=some (n,d) ↔
      (∃ v, Possible q v) ∧ ∀ v, Possible q v → v.amount=n ∧ v.reply=d := by
  rw [both_iff]
  constructor
  · rintro ⟨⟨m,f⟩,a,b⟩
    have pos := (populated q).mpr ⟨m,f⟩
    have exists' : ∃ v, Possible q v := by
      cases h : versions q with
      | nil => contradiction
      | cons x xs => exact ⟨x,(versions_iff ..).mp (by simp [h])⟩
    have first := (common_iff ..).mp a
    have second : common q Version.reply=some d := by
      simpa only [read,(check_iff ..).mpr f,Option.isSome,if_true] using b
    exact ⟨exists',fun v k => ⟨first.2 v k,((common_iff ..).mp second).2 v k⟩⟩
  · rintro ⟨⟨_,m,f,_⟩,w⟩
    have r : common q Version.reply=some d :=
      (common_iff ..).mpr ⟨⟨m,f⟩,fun v k => (w v k).2⟩
    exact ⟨⟨m,f⟩,(common_iff ..).mpr ⟨⟨m,f⟩,fun v k => (w v k).1⟩,by
      simpa only [read,(check_iff ..).mpr f,Option.isSome,if_true] using r⟩

open Trials Common.Tests
open Original.Examples (denied)
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

theorem moneyAndProof :
    joint targetCase=denied.map (fun d => (73,d)) ∧
    decideCase (test [former] 19)=denied ∧ joint (test [former] 19)=none ∧
    joint (test [early] 19)=denied.map (fun d => (73,d)) ∧
    joint (test [notice 21 cut] 19 [] .yes)=denied.map (fun d => (54,d)) ∧
    joint (test [newEarly] 73 [contract])=none ∧
    joint (test [newEarly] 73 [contract] .yes)=cleared.map (fun d => (73,d)) := by
  repeat' first | apply And.intro | rfl

end Dogma.Cession.Mail.WithoutLetter.Common.FormerFull
