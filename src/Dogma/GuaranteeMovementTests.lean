import Dogma.GuaranteeMovement
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 20000
namespace Dogma.Guarantee.Settlement.Movement.Tests
open Call Ledger

def credit (i : Nat) : Item Delivery := ⟨18,7,⟨14,i⟩,⟨11,2,1,.money 1,40⟩⟩
def loan : Item Delivery := ⟨19,7,⟨14,1⟩,⟨12,1,2,.money 1,40⟩⟩
def sale (w : Term) (xs : List (Item Delivery)) : Plan :=
  ⟨builder,Trial.site.due,Guarantee.order,w,100,xs,.yes⟩
def test (x : Plan) (n := 60) (d := 14) :=
  settleFor x (Trial.main (text x)) {amended with requested:=n} (money 1 d 2 8 n) Recourse.time

theorem atPayment :
    test (sale .plain [credit 1])=some (40,0,60) ∧
    test (sale .less [credit 1])=some (0,0,60) ∧
    test (sale .less [credit 1]) 60 15=some (0,0,60) ∧
    test (sale .less [credit 2])=none ∧ test (sale .less [credit 3])=some (40,0,60) ∧
    test (sale .less [credit 1]) 100=none ∧
    test (sale .less [{credit 1 with deal:=90}])=some (40,0,60) ∧
    test (sale .less [{credit 1 with what:={(credit 1).what with recipient:=4}}])=some (40,0,60) ∧
    test (sale .less [credit 1,credit 1])=none ∧
    test {sale .less [] with complete:=.unknown}=none ∧
    test {sale .plain [] with complete:=.unknown}=some (40,0,60) := by
  repeat' first | apply And.intro | rfl

theorem increases :
    test (sale .more [loan]) 100=some (40,0,100) ∧
    test (sale .more [credit 1]) 100=some (0,0,100) ∧
    test (sale .less [loan]) 100=some (0,0,100) ∧
    test {sale .more [loan] with more:={Trial.site.due with key:=11}} 100=none ∧
    test (sale (.deadline 14 120) []) 100 13=some (0,0,100) ∧
    test (sale (.deadline 14 120) []) 100 14=some (20,0,100) ∧
    test (sale (.deadline 14 80) []) 80 13=some (20,0,80) ∧
    test (sale (.deadline 14 80) []) 80 14=some (0,0,80) := by
  repeat' first | apply And.intro | rfl
def partial27 (k : Key) :=
  let x := sale .less [credit 1]
  settleFor x (Trial.main (text x)) {amended with requested:=60} (money k 14 2 8 27) Recourse.time
theorem identity :
    partial27 8=none ∧ partial27 18=none ∧ partial27 9=some (33,33,27) ∧
    test {sale .more [loan] with more:={Trial.site.due with basis:=.injury}} 100=none ∧
    test {sale .less [credit 1] with debt:={builder with basis:=.injury}}=none ∧
    amountAt (sale .less [credit 1,credit 1]) ⟨14,2⟩=20 ∧
    test (sale .less [credit 1,credit 1]) 20=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Settlement.Movement.Tests
