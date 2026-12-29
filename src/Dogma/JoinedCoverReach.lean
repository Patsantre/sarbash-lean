import Dogma.JoinedCoverPlea
import Dogma.WindupReach
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 8500000
namespace Dogma.Joined.Payments.Backstop
open Cession Offset
open Dogma.Personal

open Windup.Security
def beyond (y : Conclusion) := if 0 < y.preserved then y.secondPart.balance.secured else 0

theorem lawful (b p y) (h : (p,y) ∈ (evaluate b).decisions) :
    y.secondPart.balance.Safe ∧
    y.preserved = keep b.original p y.secondPart.balance := by
  have q := (books b p y h).2.2.2.2.2.2.2.1
  refine ⟨q,?_⟩
  rw [(samePlan b p y h).1]
  rfl

theorem dossier (b p y) (h : (p,y) ∈ (evaluate b).decisions) :
    let f := b.original
    Reach.pair {} (protection f y.secondPart.balance) [f.answerTo] f.closing.when
      f.observed f.noSuccessor = some (y.preserved,beyond y) := by
  intro f
  have s := (samePlan b p y h).2.1.1
  obtain ⟨r,g⟩ := lawful b p y h
  obtain ⟨d,l⟩ := liquidate f s y.secondPart.balance
  rw [Reach.results]
  refine ⟨⟨y.secondPart.balance.openDebt,d⟩,l,(sameSaved f s p _ r).1.trans g.symm,?_⟩
  have e : (Windup.atClose (protection f y.secondPart.balance).book).openAmount =
      y.secondPart.balance.openDebt := by
    simp [Windup.atClose,protection,debtBook,balance,Dogma.settle,volume]
  rw [e,show (protection f y.secondPart.balance).bond.cap =
    y.secondPart.balance.secured by rfl,Nat.min_eq_left r]
  rfl

theorem bothLimits (b p y) (h : (p,y) ∈ (evaluate b).decisions) :
    (b.original.InTime →
       y.preserved = min y.secondPart.balance.secured b.original.court.amount ∧
       beyond y = y.secondPart.balance.secured) ∧
    (¬ b.original.InTime → y.preserved = 0 ∧ beyond y = 0) := by
  have pos : 0 < b.original.court.amount := by
    obtain ⟨_,_,_,_,_,_,_,x,_⟩ := (samePlan b p y h).2.1.1.2.1
    exact x
  constructor
  · intro a
    have e := beforeClose b p y h a
    rw [← (adjusted b p y h).2] at e
    exact ⟨e,by unfold beyond; split <;> omega⟩
  · intro a
    exact ⟨missed b p y h a,by simp [beyond,missed b p y h a]⟩

theorem discrepancy (b p y) (h : (p,y) ∈ (evaluate b).decisions) :
    y.preserved < beyond y ↔ b.original.InTime ∧
      b.original.court.amount < y.written ∧ b.original.court.amount < afterSetoff b.original p y := by
  by_cases x : b.original.InTime
  · have e := (bothLimits b p y h).1 x
    rw [e.2,e.1,(adjusted b p y h).2]
    exact ⟨fun _ => ⟨x,by omega,by omega⟩,fun _ => by omega⟩
  · simp [(bothLimits b p y h).2 x,x]

def extended (f : Events) (p : Plan) (y : Conclusion) (x : Option Inquiry) : Option Nat :=
  match x with
  | none => none
  | some a => if a.caseId = ticket f then
      some (Plea.allow (defence f p a (beyond y)) y.written 0)
    else none

theorem whole_iff (b p y a n) (h : (p,y) ∈ (evaluate b).decisions) :
    extended b.original p y (some a) = some n ↔
      a.caseId = ticket b.original ∧
      ((Unopposed a ∧ n = beyond y) ∨ (¬ Unopposed a ∧ n = 0)) := by
  have lim : beyond y ≤ y.written := by
    have d := (adjusted b p y h).2
    unfold beyond
    split <;> omega
  have z : b.original.presented p = false → beyond y = 0 := by
    intro x
    exact ((bothLimits b p y h).2 (by rw [← Events.timely b.original p,x];decide)).2
  by_cases g : a.caseId = ticket b.original
  · unfold Unopposed
    by_cases u : a.personal ≠ .expiryPleadedBySurety ∧ a.borrowed ≠ .expiryPleadedBySurety <;>
      cases e : b.original.presented p <;>
      simp [extended,Plea.allow,defence,e,g,u,Nat.min_eq_left lim] <;> try apply eq_comm
    rw [z e]
    exact eq_comm
  · simp [extended,g]

end Dogma.Joined.Payments.Backstop
