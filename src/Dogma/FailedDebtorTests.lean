import Dogma.FailedDebtor
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Dogma.Plural.ShareBack
namespace LossFile

theorem found (us p n) (e : find us p=some n) : (p,n) ∈ us := by
  induction us with
  | nil => cases e
  | cons x xs ih =>
    obtain ⟨q,m⟩ := x
    rw [find] at e
    split at e
    · next k => cases k;cases e;exact .head _
    exact .tail _ (ih e)

theorem share (d t w) (h : payable d t=some w) :
    ∃ zs u, allocation d.debt.file .payers none=some zs ∧
      (d.remains,u) ∈ zs ∧ u+w.increment=w.newTotal ∧
      w.increment*(zs.length-1)+w.failed.credited=byPerson d.failed zs ∧
      sum (plus w.increment (others d.failed zs))+w.failed.credited=d.debt.file.face := by
  obtain ⟨_,_,_,_,_,⟨zs,k,i,us,l,v⟩,_⟩ := (calculateBalance ..).mp h
  have e := found _ _ _ v
  have p := (recover zs d.main (d.data w.failed) _ i d.remains w.newTotal).mp
    (by rw [l];exact e)
  obtain ⟨_,_,u,b,c⟩ := p
  exact ⟨zs,u,k,b,c,((exact ..).mp i).2.2,(conserved _ _ _ _ i).trans
    ((allocation_iff ..).mp k).1.2.2⟩
end LossFile

namespace Trials
open Pair (wire)
def ending (es : List Passive.Step) : LossFile :=
  ⟨loan,10,12,11,issue,⟨2,6⟩,.yes,.yes,paid++es⟩
def atEight (es : List Passive.Step) := (ending es).payable ⟨2,8⟩
def projected (es : List Passive.Step) := (atEight es).map fun v =>
  (v.former.openAmount,v.failed.openAmount,v.increment,v.newTotal,v.claim)

theorem unpaid500 :
    projected [wire 4 11 10 100]=some (300,400,200,600,⟨100,500,0⟩) ∧
    projected [wire 7 11 10 100]=some (400,400,200,600,⟨100,500,0⟩) ∧
    projected [wire 4 11 10 100,wire 5 12 10 100]=some (300,300,150,550,⟨100,450,0⟩) ∧
    projected [wire 4 11 10 100,wire 7 11 10 500]=some (300,400,200,600,⟨600,0,0⟩) ∧
    projected [wire 4 11 10 100,wire 7 11 10 600]=some (300,400,200,600,⟨600,0,100⟩) ∧
    projected [wire 4 11 10 100,wire 7 12 10 100]=none ∧
    projected [wire 4 11 10 500]=none ∧
    projected [wire 4 11 10 100,wire 4 11 10 100]=none ∧
    projected [wire 4 11 10 100,{wire 4 11 10 100 with deal:=20}]=projected [wire 4 11 10 100] ∧
    projected [wire 4 11 20 100]=projected [] ∧
    projected [wire 4 12 10 350]=some (400,50,25,425,⟨0,425,0⟩) ∧
    (ending []).payable ⟨2,5⟩=none ∧
    ({ending [] with known:=.unknown} : LossFile).payable ⟨2,8⟩=none ∧
    ({ending [] with expense:=.no} : LossFile).payable ⟨2,8⟩=none := by
  repeat' first | apply And.intro | rfl

def expressed (o : Object) :=
  let s := fun i p q n => Passive.Trials.act i (.paid p q o n)
  let d := {ending [] with
    debt:={loan with file:={loan.file with object:=o}}
    events:=[s 1 10 20 1000,s 2 10 20 200,s 4 11 10 100]}
  (d.payable ⟨2,8⟩).map fun z => z.claim.openAmount

theorem currencies :
    expressed (.money 1)=some 500 ∧ expressed (.money 2)=some 500 ∧
    expressed (.thing 7)=none ∧ expressed (.work 7)=none ∧ expressed (.service 7)=none := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Plural.ShareBack
