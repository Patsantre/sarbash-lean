import Dogma.EstateTrials
import Dogma.PapersBound
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
namespace Dogma.Personal.Papers
open Transfer Exceptions

theorem ruled_iff (f v xs t x p e g d k) :
    decideFile f v xs t x p e=.ruled g d k ↔
    bound f x p=true ∧ retains v f.i .title xs=some true ∧
    retains v f.i .documents xs=some d ∧ retains v f.i .security xs=some k ∧
    ∃ i l, retains v f.i .interest xs=some i ∧ retains v f.i .loss xs=some l ∧
      plus f t p.breakdown e i l=some g := by
  cases a : bound f x p with
  | false => simp [decideFile,a]
  | true =>
    cases b : retains v f.i .title xs with
    | none => simp [decideFile,a,b]
    | some b' =>
      cases b' with
      | false => simp [decideFile,a,b]
      | true =>
        cases c : retains v f.i .documents xs with
        | none => simp [decideFile,a,b,c]
        | some u =>
          cases s : retains v f.i .security xs with
          | none => simp [decideFile,a,b,c,s]
          | some w =>
            cases n : retains v f.i .interest xs with
            | none => simp [decideFile,a,b,c,s,n]
            | some i =>
              cases m : retains v f.i .loss xs with
              | none => simp [decideFile,a,b,c,s,n,m]
              | some l =>
                cases y : plus f t p.breakdown e i l <;>
                  simp [decideFile,a,b,c,s,n,m,Exceptions.evaluate,bind,Option.bind,y,and_assoc,and_comm,and_left_comm]

theorem sameFund (f v xs t x p e g d k)
    (h : decideFile f v xs t x p e=.ruled g d k) :
    convey v f x p xs t=some (made f) ∧
    g.debtor=f.i.debtor ∧ g.creditor=f.i.surety ∧ g.since=f.move.date ∧
    (g.base=0 ∨ g.base=p.total) ∧ (g.loss=0 ∨ g.loss=extraLoss f e) := by
  obtain ⟨b,c,_,_,i,l,_,_,z⟩ := (ruled_iff ..).mp h
  obtain ⟨law,_,rfl⟩ := (extras ..).mp z
  have q := ((bound_iff ..).mp b).2.2.2.1
  refine ⟨(convey_iff ..).mpr ⟨b,c,law,rfl⟩,rfl,rfl,rfl,?_,?_⟩
  · cases i <;> simp [q]
  · cases l <;> simp

namespace Hearing
open Transfer.Inheritance.Trial (thin)
def wrong : Parts := ⟨1,0,0,0,0⟩
def review (p : Parts) (e := specific) :=
  decideFile thin.payment .literal [] whenPaid thin.claim p e

theorem trial :
    wrong.total=thin.paid.total ∧
    convey .literal thin.payment thin.claim wrong [] whenPaid=none ∧
    review wrong=.outside ∧
    review thin.paid=.ruled ⟨0,2,whenPaid,1,3⟩ true true ∧
    review thin.paid {specific with payment:=6}=.ruled ⟨0,2,whenPaid,1,0⟩ true true ∧
    review thin.paid {specific with covered:=5}=.ruled ⟨0,2,whenPaid,1,0⟩ true true ∧
    draft []=.ruled ⟨0,2,whenPaid,110,3⟩ true true ∧
    draft [pd .loss]=.ruled ⟨0,2,whenPaid,110,0⟩ true true ∧
    draft [pd .interest]=.ruled ⟨0,2,whenPaid,0,3⟩ true true := by
  repeat' first | apply And.intro | rfl
end Hearing
end Dogma.Personal.Papers
