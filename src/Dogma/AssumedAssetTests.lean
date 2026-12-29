import Dogma.AssumedAssetContract
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 22000
namespace Dogma.Assumption.Protection.Property.Trials
open Protection.Tests (movement collateral)
open Assumption.Trials (late gathered)
open Defence (Time)
def ordinary : Time := ⟨2,0⟩
def after : Time := ⟨3,0⟩
def paper (m : Term) (ms : List Change) (known:=5) : Case :=
  let a := if m=.transfer then Assumption.Trials.pact .debtors else Assumption.Trials.pact .creditorAndIncoming none true .release
  let b := {collateral false with provider:=6,moves:=ms}
  ⟨⟨b.ref,9,11,m⟩,a,if m=.transfer then late a 2 else gathered a 2,
    ⟨b,11,ordinary,⟨4,0⟩,⟨known,0⟩,.yes⟩,.yes⟩
def ask (m : Term) (ms : List Change) (w:=When.atRelease) (known:=5) :=
  examine w (paper m ms known)
def complete (start stop : Time) := some (Position.mk (some start) (some stop) (some true))
def original := some (Position.mk none none (some true))
def both := some (Position.mk (some ordinary) none (some true))
def removed := some (Position.mk (some ordinary) (some ordinary) (some false))

theorem partition :
    ask .promise []=removed ∧
    ask .transfer []=original ∧ ask .release []=both ∧
    ask .transfer [movement 11 1]=complete ordinary ordinary ∧
    ask .transfer [movement 11 2]=complete ordinary ordinary ∧
    ask .release [movement 11 2]=complete ordinary ordinary ∧
    ask .transfer [movement 11 3]=complete after after ∧
    ask .release [movement 11 3]=complete ordinary after ∧
    ask .promise [movement 11 3]=removed ∧
    ask .promise [movement 11 3] .byHearing=complete ordinary ordinary ∧
    ask .transfer [movement 11 3] .atRelease 4=none ∧
    ask .promise [movement 11 2] .atRelease 4=some ⟨some ordinary,some ordinary,none⟩ ∧
    ask .release [movement 11 3,movement 11 3]=complete ordinary after ∧
    ask .transfer [movement 11 2,movement 11 3]=none ∧
    ask .release [movement 12 2]=both ∧
    ask .transfer [{movement 11 2 with fromParty:=8}]=original ∧
    ask .transfer [{movement 11 2 with toParty:=8}]=original ∧
    ask .transfer [{movement 11 2 with ref:={(movement 11 2).ref with version:=5}}]=original ∧
    ask .transfer [{movement 11 3 with known:=⟨2,0⟩}]=none := by
  repeat' first | apply And.intro | rfl

def x := paper .transfer [movement 11 2]
def y := paper .release [movement 11 2]
def check (z : Case) := examine .atRelease z
theorem authority :
    check {x with agreed:=.unknown}=none ∧
    check {x with rule:={x.rule with asset:=12}}=none ∧
    check {x with rule:={x.rule with security:=12}}=none ∧
    check {x with rule:={x.rule with kind:=.release}}=none ∧
    check {x with assents:=gathered x.base 2}=none ∧
    check {x with assents:=late x.base 3}=none ∧
    check {x with asset:={x.asset with complete:=.unknown}}=none ∧
    check {y with assents:={y.assents with assents:=⟨y.base.ref,6,⟨3,0⟩⟩::y.assents.assents}}=none ∧
    check {y with assents:={y.assents with assents:=⟨y.base.ref,6,⟨4,1⟩⟩::y.assents.assents}}=
       complete ordinary ordinary := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Protection.Property.Trials
