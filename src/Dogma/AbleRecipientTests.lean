import Dogma.AbleRecipient
set_option autoImplicit false
namespace Dogma.Deposit.Presence.Tests
open Trials

def firstRep := {rep with endedAt:=some moment}
def nextRep (k : Nat) := {rep with since:=⟨5,k⟩,paper:={rep.paper with who:=31}}
def atHome (k : Nat) (ps : List Person) :=
  {money with context:={visit:={visit with present:=ps,mandates:=[firstRep,nextRep k]},unable:=true,prevents:=[.absence,.incapacity]}}

def gap := atHome 2 [20,30,31]
def relay := atHome 1 [20,30,31]
def away := atHome 1 [20,30]
def notThere := atHome 1 [30]

theorem oneMoment :
    ground gap.context .incapacity=true ∧ ground gap.context .absence=false ∧
    recipient gap.context=false ∧ byLaw gap=true ∧
    ground relay.context .incapacity=false ∧ recipient relay.context=true ∧
    personal relay.context=false ∧ byLaw relay=false ∧
    ground away.context .incapacity=false ∧ ground away.context .absence=false ∧
    recipient away.context=false ∧ permitsDeposit .physical away=false ∧ permitsDeposit .capable away=true ∧
    permitsDeposit .capable (disable away false)=false ∧
    permitsDeposit .capable {away with context:={away.context with ready:=false}}=false ∧
    permitsDeposit .capable {away with context:={away.context with visit:={away.context.visit with site:=22}}}=false ∧
    ground notThere.context .incapacity=false ∧ ground notThere.context .absence=true ∧
    permitsDeposit .capable notThere=true ∧ permitsDeposit .physical notThere=true := by
  repeat' first | apply And.intro | rfl
end Dogma.Deposit.Presence.Tests
