import Dogma.SuretyTotal
import Dogma.Performance



set_option autoImplicit false
namespace Dogma.Personal.Volume
open Obligations.Surety (Debt Component Receipt)

def checkedPrice (x : Claim) (t : Moment) (xs : List (Item Delivery)) (reported : Nat) :=
  let a := balance (loan 7 x.price) t xs
  if Trace.ordered xs && a.openAmount == reported && a.extra == 0 then
    some (value {x with price := a.openAmount} all)
  else none

theorem price_iff (x t xs z n) :
    checkedPrice x t xs z = some n ↔ Trace.Admissible xs ∧
    (∃ q, Received (loan 7 x.price) t xs q ∧ q + z = x.price) ∧
    n = z + x.interest + max x.clause x.provenLoss + x.suitCosts := by
  have gate (g : Bool) (y : Nat) : (if g then some y else none) = some n ↔
      g = true ∧ y = n := by cases g <;> simp
  unfold checkedPrice
  dsimp only
  rw [gate]
  simp only [Bool.and_eq_true,Trace.ordered_iff,beq_iff_eq,(whole _).1,← received_iff,
    balance,settle]
  generalize volume (loan 7 x.price) t xs = u
  simp only [loan]
  constructor
  · rintro ⟨⟨⟨ok,a⟩,v⟩,n⟩
    exact ⟨ok,⟨u,rfl,by omega⟩,by omega⟩
  · rintro ⟨ok,⟨q,rfl,v⟩,p⟩
    exact ⟨⟨⟨ok,by omega⟩,by omega⟩,by omega⟩

theorem manual (x : Claim) (d day n : Nat) :
    (project x).covered all day [⟨7,d,.principal,n,none⟩] = .ok (value x all) := by
  simp [Debt.covered,project,value,slice,net,Obligations.Surety.received,
    pure,bind,Except.pure,Except.bind,all]

def paid10 : Item Delivery := ⟨30,11,⟨10,1⟩,⟨7,0,1,.money 1,10⟩⟩
theorem contrast :
    checkedPrice order ⟨10,0⟩ [paid10] 100 = some 145 ∧
    checkedPrice order ⟨10,1⟩ [paid10] 100 = none ∧
    checkedPrice order ⟨10,1⟩ [paid10] 90 = some 135 ∧
    checkedPrice {order with price:=110} ⟨10,1⟩ [paid10] 100 = some 145 ∧
    checkedPrice order ⟨10,1⟩ [paid10,paid10] 80 = none ∧
    checkedPrice order ⟨10,1⟩ [{paid10 with what:={paid10.what with recipient:=3}}] 100 =
      some 145 ∧
    Promise.actual (test all) [project order] [⟨7,10,.principal,10,none⟩] = some 145 ∧
    Promise.actual (test all) [project {order with price:=90}] [⟨7,10,.principal,10,none⟩] =
      some 135 := by decide
end Dogma.Personal.Volume
