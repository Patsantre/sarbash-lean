import Dogma.ReturnLog
set_option autoImplicit false
namespace Dogma.One.History.ReturnLog.Tests
open Gain

def goods : Bond := ⟨1,7,1,.agreement,10,20,.doAct,.thing 4,1⟩
def price : Bond := ⟨2,7,1,.agreement,20,10,.doAct,.money 1,12⟩
def original : Row := ⟨right,.original⟩
def back (k n pos : Nat) (target : Key := 3) (p : Person := 20) : Row :=
  ⟨⟨k,7,⟨1,pos⟩,⟨target,10,p,.money 1,n⟩⟩,.repayment⟩
def page (xs : List Row) (pos : Nat := 9) : Ledger :=
  ⟨goods,price,.void,some true,⟨1,5⟩,xs,⟨1,pos⟩⟩
def test (n : Nat) (pos : Nat := 9) :=
  statement (page [original,back 4 4 5,back 5 n 6] pos)
def paidSix := back 4 6 5
def twin : Row := ⟨{right with uid:=4,time:=⟨1,4⟩},.original⟩

theorem cumulative :
    test 2 4 = none ∧ test 2 5 = some [(restore right,⟨4,2,0⟩)] ∧
    test 2 6 = some [(restore right,⟨6,0,0⟩)] ∧
    test 1 = some [(restore right,⟨5,1,0⟩)] ∧
    test 3 = none ∧ test 3 5 = test 2 5 ∧
    statement (page [original]) = some [(restore right,⟨0,6,0⟩)] ∧
    statement (page [original,paidSix]) = some [(restore right,⟨6,0,0⟩)] := by decide

theorem why :
    RestoredAll.initial (RestoredAll.File.mk 7 10 20 .void (some true)
      [right,paidSix.act] ⟨1,9⟩) = some [restore right,restore paidSix.act] ∧
    statement (page [original,{paidSix with purpose:=.original}]) = none ∧
    statement (page [original,{paidSix with purpose:=.unclear}]) = none ∧
    statement (page [original,twin,back 5 6 5]) =
      some [(restore right,⟨6,0,0⟩),(restore twin.act,⟨0,6,0⟩)] ∧
    statement (page [original,twin,back 5 6 5 4]) =
      some [(restore right,⟨0,6,0⟩),(restore twin.act,⟨6,0,0⟩)] := by decide

theorem boundary :
    statement (page [original,back 4 6 5 3 21]) = none ∧
    statement (page [original,back 4 6 5 2]) = none ∧
    statement (page [original,back 4 6 3]) = none ∧
    statement (page [original,back 4 6 4]) = none ∧
    statement (page [back 4 6 2,original]) = none ∧
    statement (page [original,back 3 6 5]) = none ∧
    statement (page [original,paidSix,paidSix]) = none ∧
    statement (page [original,paidSix,{back 5 7 10 with purpose:=.unclear}]) =
      some [(restore right,⟨6,0,0⟩)] := by decide

end Dogma.One.History.ReturnLog.Tests
