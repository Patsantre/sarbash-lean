import Dogma.BatchCases

set_option autoImplicit false
namespace Dogma.Exchange.Batch.Archive
open Trials

def parcel := sale 4 10
def upfront := sale 4 10 .advance
def allPrice (units overrideLaw : Nat) :=
  let r : Rule := {special:=if overrideLaw == 1 then some true else none}
  (sue .accepted upfront r (record units 0) cut {} (priceClaim upfront 40) none).map
    (fun a => if a == .pass then 40 else 0)

def notCovered (units paid : Nat) := do
  let xs := record units paid
  let z ← totals parcel xs cut
  let n ← limitAt parcel xs cut
  pure (openPrice parcel z - n)

def code : Answer → Nat
  | .pass => 1
  | .amount => 2
  | .insufficient => 3
  | .suspension => 4
  | .early => 5
  | .wrongParty => 6

def lawsuit (units paid asked declaration : Nat) :=
  let prior := if declaration == 1 then some (hold 10) else none
  (sue .accepted parcel {} (record units paid) cut {} (priceClaim parcel asked) prior).map code

def configure (policy : Nat) : Limits :=
  match policy with
  | 0 => {}
  | 1 => {agreed:=some 40}
  | 2 => {mandatory:=some 5}
  | _ => {mandatory:=some 0}

def curable (day policy units cure : Nat) : Option Nat := do
  let o := {parcel with rules:={suspend:=configure policy}}
  let xs := record units 0 ++
    (if cure == 1 && units < 4 then [sent o.lot (4-units) 11 ⟨3,1⟩] else [])
  let result ← view .author .suspend o xs (seenAt day)
  match result with
  | .deferred _ => some 0
  | .fixed n => some n
  | _ => none

theorem scope :
    allPrice 3 0 = some 0 ∧
    sue .accepted upfront {} (record 3 0) cut {} (priceClaim upfront 30) none = some .pass ∧
    allPrice 3 1 = some 40 ∧ allPrice 4 0 = some 40 ∧
    notCovered 2 10 = some 10 ∧ notCovered 2 25 = some 0 ∧
    lawsuit 2 10 10 1 = some 1 ∧ lawsuit 2 11 10 1 = some 3 ∧
    lawsuit 2 10 21 1 = some 4 ∧ lawsuit 2 10 31 1 = some 2 ∧
    curable 1 0 2 1 = some 0 ∧ curable 2 0 2 1 = some 20 ∧ curable 3 0 2 1 = some 0 ∧
    curable 3 1 2 0 = some 40 ∧ curable 3 2 2 0 = some 5 ∧ curable 3 3 2 0 = some 0 := by decide

end Dogma.Exchange.Batch.Archive
