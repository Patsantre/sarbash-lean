import Dogma.WindupTrials
set_option autoImplicit false
namespace Dogma.Windup.Fund




structure Sources where
  ledger : Ledger
  fromReserve : Nat
  fromOther : Nat
  reserveLeft : Nat
  otherLeft : Nat
  deriving Repr, DecidableEq

def splitFunds (z : Ledger) (extra : Nat) : Sources :=
  ⟨z,min z.reserved z.used,z.used-z.reserved,z.reserved-z.used,
    extra-(z.used-z.reserved)⟩

def funded (p : Plan) (c s : Moment) (xs : List (Item Delivery)) (extra : Nat) :=
  (run p c s xs).bind fun z =>
    if z.used ≤ z.reserved+extra then some (splitFunds z extra) else none


def Accounts (v : Sources) (extra : Nat) :=
  v.fromReserve+v.reserveLeft=v.ledger.reserved ∧
  v.fromOther+v.otherLeft=extra ∧
  v.fromReserve+v.fromOther=v.ledger.used ∧
  (v.fromOther=0 ∨ v.reserveLeft=0)

theorem financing (p c s xs extra v) :
    funded p c s xs extra=some v ↔ run p c s xs=some v.ledger ∧ Accounts v extra := by
  cases v with
  | mk z a b d f =>
    simp only [funded,Accounts]
    cases run p c s xs with
    | none => simp
    | some w =>
      simp only [Option.bind_eq_bind, Option.bind, Option.some.injEq]
      by_cases h : w.used ≤ w.reserved+extra
      · simp [h,splitFunds]
        rintro rfl
        omega
      · simp [h]
        intro g
        subst z
        omega

theorem noReuse (p c s xs extra v) (h : funded p c s xs extra=some v) :
    v.ledger.used+v.reserveLeft+v.otherLeft=v.ledger.reserved+extra ∧
    v.fromReserve+v.fromOther+v.ledger.outstanding=accrued p c ∧
    v.ledger.used+v.ledger.outstanding+v.ledger.future=target p ∧
    (v.ledger.used>v.ledger.reserved ↔ 0<v.fromOther) := by
  obtain ⟨e,a,b,d,f⟩ := (financing ..).mp h
  have k := balances _ _ _ _ _ e
  omega

theorem canFinance (p c s xs extra z) (h : run p c s xs=some z) :
    (∃ v, funded p c s xs extra=some v) ↔ z.used-z.reserved≤extra := by
  simp [funded,h]
  omega

section
open Dogma.Windup.Tests
open Dogma.Mortal.Tests (day)
theorem differentPockets :
    funded fund (day 16) cut [Tests.capital 12] 0=some ⟨⟨12,0,0,12,0⟩,0,0,12,0⟩ ∧
    funded fund (day 16) cut [Tests.capital 6,received 2 13] 0=
      some ⟨⟨6,6,2,10,0⟩,2,0,4,0⟩ ∧
    account 16 [received 12 15]=some ⟨0,12,12,0,0⟩ ∧
    funded fund (day 16) cut [received 12 15] 0=none ∧
    funded fund (day 16) cut [received 12 15] 12=some ⟨⟨0,12,12,0,0⟩,0,12,0,0⟩ ∧
    funded fund (day 16) cut [Tests.capital 6,received 4 13,{received 8 15 with uid:=3}] 5=none ∧
    funded fund (day 16) cut [Tests.capital 6,received 4 13,{received 8 15 with uid:=3}] 6=
      some ⟨⟨6,6,12,0,0⟩,6,6,0,0⟩ := by
  repeat' first | apply And.intro | rfl
end
end Dogma.Windup.Fund
