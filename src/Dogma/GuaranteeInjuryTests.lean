import Dogma.GuaranteeInjury
import Dogma.GuaranteeCopiesTests
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 6500000
namespace Dogma.Guarantee.Harm.Injury.Trial
def a : Finding := ⟨5,8,1,11,.demand,.yes⟩
def falseDoc := {a with source:=.leaf 8}
def x : File := ⟨Call.Bundle.Trial.send Call.prescribed,11,100,Call.amended,
  [Review.old,{Unified.eight with actual:=some false}],Ledger.money 11 14 2 8 100,
  ⟨18,1⟩,none,none,.yes,.yes,[a],0,[]⟩
def r (n : Nat) : Item Main.Refund := ⟨12,5,⟨16,1⟩,⟨11,2,3,.money 1,n,true⟩⟩
def fee : Main.Funding := ⟨2,12,8,5,true⟩
def y (n : Nat) := {x with back:=some (r n),charge:=some fee,findings:=[falseDoc,a]}
def bridge := {y 70 with anyway:=40}

theorem transferred :
    award x 0=some ⟨100,0,0⟩ ∧ award (y 40) 40=some ⟨60,40,3⟩ ∧
    award (y 100) 100=some ⟨0,100,3⟩ ∧ award (y 101) 100=none ∧
    award {y 40 with charge:=some {fee with causal:=false}} 40=some ⟨60,40,0⟩ ∧
    award {y 40 with charge:=some {fee with principal:=3}} 40=none ∧
    award {y 40 with back:=some {r 40 with time:=⟨14,2⟩}} 40=none ∧
    award {y 40 with back:=some {r 40 with what:={(r 40).what with payment:=8}}} 40=none ∧
    award {y 40 with back:=some {r 40 with what:={(r 40).what with toParty:=1}}} 40=none ∧
    award {y 40 with closed:=.unknown} 40=none := by
  repeat' first | apply And.intro | rfl

theorem connection :
    reasons (y 40)=⟨true,true⟩ ∧
    award {x with findings:=[falseDoc],baseless:=.no} 0=some ⟨100,0,0⟩ ∧
    award {x with findings:=[falseDoc],marks:=[Review.old,Unified.eight]} 0=none ∧
    award {x with findings:=[{falseDoc with payment:=12}]} 0=none ∧
    award {x with findings:=[{a with byWhom:=3}]} 0=none ∧
    award {x with findings:=[{a with caused:=.unknown}]} 0=none ∧
    award {x with baseless:=.no} 0=none ∧
    award {x with money:=Ledger.money 11 14 2 9 100} 0=none := by
  repeat' first | apply And.intro | rfl

theorem range :
    award bridge 29=none ∧ award bridge 30=some ⟨30,30,3⟩ ∧
    award bridge 60=some ⟨0,60,3⟩ ∧ award bridge 61=none ∧
    award {bridge with known:=[⟨40,0⟩]} 60=none ∧
    award {bridge with known:=[⟨40,0⟩]} 30=some ⟨30,30,3⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Harm.Injury.Trial
