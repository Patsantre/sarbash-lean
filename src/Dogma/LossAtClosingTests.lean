import Dogma.LossAtClosingProof
import Dogma.LawfulMeasureTests
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5500000
namespace Dogma.Personal.End.General.Damages.Tests
open Dogma.Redress Dogma.Redress.ExchangeFile.Recovery.Examples
open Promise.Window (workFile lossCover)

def t (p : Nat) : Moment := ⟨3,p⟩
def job : Personal.File := {workFile with debt:={workFile.debt with units:=10}}
def guarantee := {lossCover with catalogue:=[job.debt]}
def loss : Loss := ⟨56,11,7,1,0,t 3,true,1,37⟩
def wrong (p : Nat) : Fault.File := {file .yes with
  breach:=⟨job.debt,t 2,.missing⟩, wrongful:=⟨t p,.yes⟩,
  grade:=some (t p,.simple), review:=⟨⟨t p,.no⟩,⟨t p,.yes⟩⟩}

def closed : Windup.Entry := ⟨55,0,t 9,.liquidation,.yes,t 10,.unknown⟩
def root : Case :=
  ⟨⟨job.debt,⟨7,100,1,2,⟨1,1⟩,t 12,t 1,40⟩⟩,⟨⟨job.debt,closed,[]⟩,1,t 9,t 10,.yes⟩,
    job,guarantee,wrong 4,loss,[]⟩
def petition (p : Nat) : Petition := ⟨7,1,⟨56,100,1,2,t p,.court,0,10⟩⟩
def pay (k : Nat) : Item Delivery := ⟨5,11,t 7,⟨56,0,1,.money 1,k⟩⟩
def run (x : Case) (ps := [petition 5]) (v := ProofDate.filing) :=
  resolve x v {} ps

theorem twoLimits :
    run root=some (10,37) ∧
    run root [petition 5,petition 5]=some (10,37) ∧
    run {root with paid:=[pay 7]}=some (3,30) ∧
    run {root with paid:=[{pay 7 with time:=t 4}]}=some (3,30) ∧
    run {root with paid:=[pay 37]}=some (0,0) ∧
    run {root with loss:={loss with units:=50},paid:=[pay 7]}=some (10,40) ∧
    run {root with loss:={loss with units:=50},paid:=[pay 13]}=some (7,37) := by
  repeat' first | apply And.intro | rfl

def forged (p : Demand) := run root [{petition 5 with paper:=p}]
def mixed (z : Delivery) := run {root with paid:=[{pay 7 with what:=z}]}

theorem noSubstitution :
    run root [{petition 5 with original:=9}]=some (0,0) ∧
    run root [{petition 5 with currency:=2}]=some (0,0) ∧
    forged {(petition 5).paper with debt:=7}=some (0,0) ∧
    forged {(petition 5).paper with target:=0}=some (0,0) ∧
    forged {(petition 5).paper with source:=0}=some (0,0) ∧
    forged {(petition 5).paper with warranty:=55}=some (0,0) ∧
    mixed {(pay 7).what with forKey:=7}=none ∧
    mixed {(pay 7).what with giver:=2}=none ∧
    mixed {(pay 7).what with recipient:=2}=none ∧
    mixed {(pay 7).what with object:=.money 2}=none ∧
    run {root with paid:=[pay 7,pay 7]}=none ∧
    run {root with paid:=[{pay 7 with time:=t 2}]}=none ∧
    run {root with paid:=[{pay 7 with time:=t 9}]}=none := by
  repeat' first | apply And.intro | rfl

theorem limitOfReading :
    run {root with facts:=wrong 6}=some (0,0) ∧
    run {root with facts:=wrong 6} [petition 5] .liquidation=some (10,37) ∧
    run {root with facts:=wrong 6} [petition 2] .liquidation=some (0,0) ∧
    run {root with facts:=wrong 10}=none ∧
    run {root with loss:={loss with linked:=false}}=none ∧
    run {root with loss:={loss with victim:=2}}=none ∧
    run {root with loss:={loss with id:=7}}=none ∧
    run {root with security:={root.security with surety:={root.security.surety with cap:=41}}}=none ∧
    run {root with closing:={root.closing with noSuccessor:=.unknown}}=none ∧
    run root [petition 9]=some (0,0) ∧
    run root [petition 10]=some (0,0) := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.End.General.Damages.Tests
