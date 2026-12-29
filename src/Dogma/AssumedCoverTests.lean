import Dogma.AssumedShieldTests
set_option autoImplicit false
set_option maxHeartbeats 9100000
set_option maxRecDepth 27000
namespace Dogma.Assumption.Protection.Backup.Tests
open Obligations.DebtAssumption
open Protection.Tests (collateral)

def asset (gs : List Grant) := {collateral false with permissions:=gs}
def review (gs : List Grant) (v:=PledgeLaw.bilateral) (n:=0) (refusal:=false) :=
  pledge v (third (asset gs) n (if refusal then early else none))
def only := {agreed with agreedWithCreditor:=false}
def unknown := {agreed with known:=⟨11,0⟩}
def asBefore (gs : List Grant) (n:=0) (deny:=false) :=
  original (third (asset gs) n (if deny then early else none))

theorem states :
    review []=no ∧ review [agreed]=yes ∧
    review [only] .permission=yes ∧ review [only] .bilateral=no ∧
    review [unknown]=waiting ∧ review [unknown,agreed]=yes ∧
    review [agreed,unknown]=yes ∧
    review [{agreed with known:=⟨0,0⟩}]=none ∧
    review [{agreed with transfer:={personal.ref with version:=5}}]=no ∧
    review [{agreed with creditor:=9}]=no ∧ review [{agreed with provider:=6}]=no ∧
    review [{agreed with security:=8}]=no ∧ review [{agreed with debtors:=none}]=no ∧
    review [{agreed with effective:=⟨2,1⟩,known:=⟨2,2⟩}]=no ∧
    review [agreed] .bilateral 40=yes 60 ∧ review [] .bilateral 0 true=before ∧
    review [agreed] .bilateral 40 true=both 60 ∧
    review [unknown] .bilateral 40 true=some ⟨some true,none,some 60⟩ ∧
    asBefore [only]=.ok ⟨.ended,10,0⟩ ∧
    asBefore [agreed] 40 true=.ok ⟨.both,10,60⟩ ∧
    asBefore [unknown] 40 true=.error .evidence ∧
    asBefore [unknown,agreed] 40 true=.ok ⟨.both,10,60⟩ := by
  repeat' first | apply And.intro | rfl

def principal (n : Nat) (m : Option Defence.Time) :=
  ((debt n m).claims ⟨9,0⟩ ⟨10,0⟩ (fun _ => id)).toOption.map fun a =>
    (a.remaining,a.againstOriginal,a.againstIncoming)
def amount (who n : Nat) : Option (Obligations.Obligation Person Nat) := some ⟨who,1,.perform n⟩
def value (gs : List Grant) (n : Nat) :=
  let x := third (asset gs) n
  x.record.pledgeProceeds x.security 11 ⟨90,30⟩ (whenAt x) (through x)
theorem account :
    principal 0 none=some (100,none,amount 7 100) ∧
    asBefore []=.ok ⟨.ended,10,0⟩ ∧ value [] 0=.ok 0 ∧
    value [agreed] 0=.ok 60 ∧ principal 40 none=some (60,none,amount 7 60) ∧
    value [agreed] 40=.ok 60 ∧ value [agreed] 60=.ok 40 ∧
    principal 60 none=some (40,none,amount 7 40) ∧
    principal 40 early=some (60,amount 6 60,amount 7 60) ∧
    asBefore [agreed] 40 true=.ok ⟨.both,10,60⟩ ∧
    principal 100 early=some (0,none,none) ∧ value [agreed] 100=.ok 0 := by
  repeat' first | apply And.intro | rfl
end Dogma.Assumption.Protection.Backup.Tests
