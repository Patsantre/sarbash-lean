import Dogma.ClosedRate
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 9500000
namespace Dogma.Redress.ForcedUse.Bank.Tests
open Venue.Bank (bank)
def old := bank 1 51
def other := bank 2 52
def received : Item Letter := ⟨71,2,⟨3,2⟩,⟨7,20,10,2,22,⟨2,0⟩⟩⟩
def forty : Item Delivery := ⟨72,2,⟨3,3⟩,⟨7,10,20,.money 1,40⟩⟩
def deal : Loan :=
  ⟨⟨DemandTime.b,.household,.household,.loan,.silent,.includeFee⟩,
   ⟨0,0⟩,⟨0,9⟩,old,⟨1,0⟩,other,⟨1,2⟩,some received,⟨7,10,.money 1,100⟩,
    true,some forty,⟨4,9⟩,some ⟨4,9⟩,none,.usable⟩
def trace (x : Loan) (d p : Nat) (n:=0) (ground:=true) := inquiry .causal x n ⟨d,p⟩ ground
def letter (q : Letter) :=
  trace {deal with paid:=none,message:=some {received with what:=q}} 3 2

theorem stages :
    trace deal 0 7=some (true,false) ∧ trace deal 1 0=some (false,false) ∧
    trace deal 2 1=some (false,false) ∧ trace deal 3 1=some (false,false) ∧
    trace deal 3 2=some (true,true) ∧ trace deal 3 2 0 false=some (true,false) ∧
    trace deal 3 3 39=some (false,false) ∧ trace deal 3 3 40=some (true,true) ∧
    trace deal 3 3 100=none ∧ trace deal 5 0=none ∧
    trace {deal with sole:=false} 2 1=some (true,true) ∧
    trace {deal with funds:={deal.funds with amount:=99}} 2 1=some (true,true) ∧
    trace {deal with throughCut:=none} 2 1=none ∧
    trace {deal with relation:={deal.relation with contract:=.excludeFee}} 3 2=some (false,true) ∧
    trace {deal with paid:=none} 3 3=some (true,true) := by
  repeat' first | apply And.intro | rfl

theorem channel :
    letter received.what=some (true,true) ∧
    letter {received.what with owner:=11}=some (false,false) ∧
    letter {received.what with toParty:=12}=some (false,false) ∧
    letter {received.what with key:=8}=some (false,false) ∧
    letter {received.what with bank:=1}=some (false,false) ∧
    letter {received.what with account:=other.bankAccount}=some (false,false) ∧
    trace {deal with next:={other with client:=33}} 3 2=none ∧
    trace {deal with paid:=some {forty with time:=⟨3,1⟩}} 3 2=none ∧
    trace {deal with paid:=some {forty with what:={forty.what with giver:=33}}} 3 2=none ∧
    trace {deal with paid:=some {forty with what:={forty.what with recipient:=33}}} 3 2=none ∧
    trace {deal with cut:=⟨3,1⟩} 3 1=some (false,false) := by
  repeat' first | apply And.intro | rfl

def daily (p : Nat) (n:=3) := fee .impossible deal (fun i => ⟨i,p⟩) (fun _ => some 1) 1 n

theorem rates :
    daily 1=some 0 ∧ daily 2=some 100 ∧ daily 3=some 60 ∧
    daily 3 4=some 120 ∧ daily 3 5=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.ForcedUse.Bank.Tests
