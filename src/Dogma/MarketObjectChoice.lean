import Dogma.MarketObjectTests
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace Dogma.Injury.Replace.MarketObject.Tests


def nearby (x : Nat) := {q 7 with product:=.right 83,price:=x}
def localEvidence := {rate 7 with objects:=subjects 83}
def double (x : Nat) :=
  {abroad with quotes:=[q 12,nearby x],findings:=[rate 12,localEvidence]}
def alternative (x : Nat) := {double x with route:=some {trip with other:=none}}

theorem oneMarket :
    answers (double 118)=[18] ∧ answers (alternative 118)=[18] ∧
    answers (double 95)=[0] ∧
    answers {abroad with route:=some {trip with objects:=subjects 83}}=[] ∧
    answers {abroad with route:=some {trip with freight:=some 1,other:=some 0}}=[26] ∧
    answers {abroad with route:=some {trip with freight:=some 1,other:=none}}=[] ∧
    answers {order {d with each:=112} with quotes:=[q 7,q 12],route:=some trip}=[12] ∧
    answers {home with access:=.uncertain}=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Injury.Replace.MarketObject.Tests
