import Dogma.CessionMailBridge
import Dogma.CessionLastHolder
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Cession.Mail

theorem fixedPayment (b k : Box) (s : State) (x : Item Delivery) (p : Permitted b k x.time)
    (q : unresolved b x.time s.history (x.what.recipient==s.current.b.creditor)=false) :
    consume k s x=consume b s x := by
  have a : addressee k s x=addressee b s x := by
    cases h : x.what.recipient==s.current.b.creditor
    · rw [h] at q
      simp only [addressee,fixedTarget b k _ _ s.first p q]
    · simp only [addressee,h,Bool.true_or]
  simp only [consume,discharge,a]

theorem stableCredit (b k : Box) (s : State) (x : Item Delivery)
    (p : Permitted b k x.time) (u : uncertain b s x.time x.what.recipient=false) :
    consume k s x=consume b s x := by
  have a : addressee k s x=addressee b s x := by
    rcases ((determined ..).mp u).2 with e|d
    · simp [addressee,e]
    have same : (x.what.recipient == target k x.time s.first s.history) =
        (x.what.recipient == target b x.time s.first s.history) := by
      rw [Bool.eq_iff_iff];simpa only [beq_iff_eq] using d k p
    simp only [addressee,same]
  simp only [consume,discharge,a]

theorem orderedPayment (b k : Box) (s : State) (i d t y u)
    (p : Permitted b k t) (h : next b s ⟨i,d,t,.pay y⟩=some u) :
    u=consume k s ⟨i,d,t,y⟩ := by
  simp only [next] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · next z =>
      exact (Option.some.inj h).symm.trans
        (stableCredit b k s ⟨i,d,t,y⟩ p (Bool.eq_false_iff.mpr z)).symm

namespace Trials
open Cession.Trials
def late (pos : Nat) := letter m 3 10 pos
def penultimate (pos : Nat) :=
  runAt (inbox [letter u 6 6 2,letter m 3 6 pos])
    [changeOf m,changeOf u,payAt 30 3 1 6 4,changeOf v]

theorem previousOrder :
    penultimate 3=some (8,7,100,0,0,1) ∧
    penultimate 4=penultimate 3 ∧ penultimate 5=penultimate 3 ∧
    actual [y,late 1]=some (8,7,60,0,40,0) ∧
    actual [y,late 2]=actual [y,late 1] ∧ actual [y,late 3]=actual [y,late 1] ∧
    actual [late 2,y]=actual [y,late 1] ∧
    actual [late 2,y] 6=some (8,7,100,0,0,40) ∧
    Archive.oldRun [y,late 2]=some (8,7,60,[]) ∧
    actual [late 2,y,latest 2]=none ∧
    actual [late 2,y,latest 2] 8=some (8,8,60,40,0,0) ∧
    actual [latest 2,latest 1,y]=some (8,8,100,0,0,40) ∧
    actual [{late 2 with sent:=⟨10,3⟩},y]=none := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Cession.Mail
