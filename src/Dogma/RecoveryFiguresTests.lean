import Dogma.RecoveryLink
import Dogma.CoverSignTests
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Dogma.Redress.Release.Worth.Tests
open Court.Missing (order)
open Sign.Tests (pos d)
open Exchange (sent)

def book : Study :=
  ⟨order,9,⟨1,1⟩,pos 1,pos 5,1,13,11,12,3,.yes,106,106,0,0,none,[]⟩
def other : Buy := ⟨d,7,8,106,true,true⟩
def bought : Study := {book with buy:=some other}
def art (s : Study) : Case := ⟨s,true,[],.ordinary⟩

def price := sent order.cash 100 10 ⟨1,2⟩
def back (n := 100) := sent (refund book) n 11 (pos 2)
def spent := sent (cost other) 111 12 (pos 3)
def got := sent (second other) 1 13 (pos 4)
def repay (n : Nat) := sent (entry book 12 106) n 14 (pos 6)
def fine (n i : Nat) := sent (entry book 11 3) n (i+10) (pos i)

def figures (s : Study) (xs : Exchange.Batch.Entries) :=
  (review (art s) xs (pos 9) .economic .distinct).map fun r =>
    (r.sums.priceBack,r.sums.spent,r.gap,r.applied,r.ideal,r.actual,r.withItem,r.assembled)

theorem gain :
    figures book [price,repay 6]=some (0,0,106,6,6,-94,12,false) ∧
    figures book [price,back 100,repay 6]=some (100,0,6,6,6,6,112,false) ∧
    figures book [price,back 99,repay 6]=some (99,0,7,6,6,5,111,false) ∧
    figures book [price,repay 106]=some (0,0,106,106,6,6,112,false) ∧
    figures {book with spare:=1} [price,repay 106]=some (0,0,106,106,6,6,112,true) ∧
    figures book [price,repay 107]=some (0,0,106,106,6,6,112,false) := by
  repeat' first | apply And.intro | rfl

def packet := [price,spent,got,repay 111]
theorem cover :
    figures bought packet=some (0,111,111,111,6,6,112,true) ∧
    figures {bought with extra:=0} packet=some (0,111,111,111,6,6,6,true) ∧
    figures {bought with extra:=3,taking:=4} packet=some (0,111,111,111,6,6,5,true) ∧
    figures {bought with buy:=some {other with fitsProduction:=false}} packet=
      some (0,111,111,111,6,6,112,false) ∧
    figures bought [price,back 100,spent,got,repay 11]=some (100,111,11,11,6,6,112,true) ∧
    figures bought [price,back 100,spent,got,repay 10]=some (100,111,11,10,6,5,111,true) := by
  repeat' first | apply And.intro | rfl

theorem link :
    figures bought [price,got,repay 111]=none ∧
    figures bought [price,spent,repay 111]=none ∧
    figures bought [price,spent,{got with uid:=spent.uid},repay 111]=none ∧
    figures bought [price,{spent with time:=pos 2},got,repay 111]=none ∧
    figures bought [price,{spent with what:={spent.what with units:=110}},got,repay 111]=none ∧
    figures bought [price,spent,{got with what:={got.what with recipient:=2}},repay 111]=none ∧
    figures {bought with buy:=some {other with deal:={d with comparable:=.unknown}}} packet=none ∧
    figures book [price,back 101,repay 5]=none ∧
    figures book [price,{back 100 with time:=pos 6}]=none ∧
    figures book [price,{repay 106 with what:={(repay 106).what with giver:=5}}]=none ∧
    figures book [{price with time:=⟨1,0⟩},repay 106]=none ∧
    figures book [price,price]=none ∧
    figures {book with payback:=12} [price,repay 106]=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Release.Worth.Tests
