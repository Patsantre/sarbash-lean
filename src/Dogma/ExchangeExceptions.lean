import Dogma.WholePrice
import Dogma.BatchCases

set_option autoImplicit false
namespace Dogma.Exchange.Batch.Exception

theorem admissible (o xs z t r n h k)
    (q : totals o xs t=some z) (div : divisible o=true)
    (given : reserved o xs t .seller h=some k) :
    sue .accepted o r xs t {} (priceClaim o n) h=some .pass ↔
      0<n ∧ mature o z t=true ∧ z.paid+k+n≤o.cash.units ∧
      (r.special=some true ∨ r.special=none ∧ r.agreed=some true ∨
        z.paid+n≤acceptedValue o z) := by
  have money := (received_iff ..).mpr ((totals_iff ..).mp q).2.2
  have keys := Equivalent.clean _ _ _ _ _ _ q given
  simp only [sue_iff,← totals_iff,q,Option.some.injEq]
  simp [keys,coveredClaim,div,Passes,priceClaim,sued,basedOnAcceptance,input,money,given,
    basis,PairedRelief,sufficient,author,acceptedValue,and_assoc,or_assoc]

open Trials
def partialSale := {pack with rules:={suspend:=⟨some 35,some 100⟩}}
def sell (r : Rule) (k n : Nat) :=
  sue .accepted partialSale r [piece] cut {} (priceClaim partialSale n) (some (hold k))
def allow : Rule := {agreed:=some true}
theorem bounded :
    reserved partialSale [piece] cut .seller (some (hold 35))=some 35 ∧
    view .author .abandon partialSale [piece] cut=some (.fixed 60) ∧
    sell {} 35 40=some .pass ∧ sell {} 35 41=some .insufficient ∧
    sell allow 35 65=some .pass ∧ sell allow 35 66=some .suspension ∧
    sell allow 36 40=none ∧
    sell {allow with special:=some false} 35 41=some .insufficient ∧
    sell {special:=some true,agreed:=some false} 35 65=some .pass := by
  repeat' first | apply And.intro | rfl

end Dogma.Exchange.Batch.Exception

namespace Dogma.Exchange.Restriction
open Trials



structure Act where
  noHold : Bool
  noExit : Bool
  deriving Repr, DecidableEq

def limit (ban : Bool) : Limits := ⟨if ban then some 0 else none,some power.second.units⟩
def answer (a : Act) : Bool × Bool :=
  let c : Case := ⟨power,due,[],⟨limit a.noHold,limit a.noExit⟩⟩
  (available c power.second.debtor .suspend cutoff false,
   available c power.second.debtor .abandon cutoff false)

theorem both (a : Act) : answer a = (!a.noHold,!a.noExit) := by
  cases a with
  | mk s r => cases s <;> cases r <;> rfl

theorem possible (laws : List Act) (x y : Bool) :
    (x,y) ∈ laws.map answer ↔ ∃ a ∈ laws, (!a.noHold)=x ∧ (!a.noExit)=y := by
  simp only [List.mem_map,both,Prod.mk.injEq]

theorem common :
    [Act.mk true false,Act.mk false true].map answer=[(false,true),(true,false)] ∧
    [Act.mk true true].map answer=[(false,false)] ∧
    [Act.mk false false].map answer=[(true,true)] ∧
    ([] : List Act).map answer=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Exchange.Restriction
