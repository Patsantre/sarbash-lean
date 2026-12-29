import Dogma.ContractorDelayTests
set_option autoImplicit false
namespace Dogma.Optional.Contractor.Delay
open Redress

def earlier : Loss := {harm with atTime:=⟨8,1⟩,units:=2}
def transfer := {pay 1 with time:=⟨8,2⟩}
def second := {transfer with uid:=6,time:=⟨8,4⟩}
def other := {transfer with what:={transfer.what with forKey:=83}}
def now (xs : Payments) := book ⟨8,0⟩ actual checkAt earlier true xs

theorem prior :
    actual.start.time=⟨8,3⟩ ∧
    covered ⟨8,0⟩ actual checkAt earlier true=true ∧
    demand (missed ⟨8,0⟩) checkAt earlier true [transfer]=some 1 ∧
    account checkAt actual 2 [transfer]=none ∧
    now [transfer]=some ⟨1,1,0⟩ ∧ now [other]=some ⟨0,2,0⟩ ∧
    now [other,second]=some ⟨1,1,0⟩ ∧ now [transfer,second]=some ⟨2,0,0⟩ ∧
    now [transfer,transfer]=none ∧
    now [{transfer with time:=⟨8,0⟩}]=some ⟨0,2,0⟩ ∧
    now [{transfer with time:=⟨8,1⟩}]=some ⟨1,1,0⟩ ∧
    now [{transfer with uid:=actual.offer.uid}]=none := by
  repeat' first | apply And.intro | rfl
end Dogma.Optional.Contractor.Delay
