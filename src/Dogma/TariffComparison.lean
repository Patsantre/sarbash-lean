import Dogma.TariffOrder

set_option autoImplicit false
namespace Dogma.Forfeit.Law.Schedule
open Obligations.Penalty (Tariff)
theorem witness (a b : Tariff) : a.boundedBy b=false ↔
    ∃ n, b.scaledAt n<a.scaledAt n := by
  rw [←Bool.not_eq_true,allBases]
  constructor
  · intro h
    by_cases p : ∃ n, b.scaledAt n<a.scaledAt n
    · exact p
    · exact False.elim (h fun n => Nat.le_of_not_lt (fun y => p ⟨n,y⟩))
  · rintro ⟨n,h⟩ a
    exact Nat.not_lt_of_ge (a n) h

theorem increase (v s a canRaise) : compare v s a canRaise=higher a ↔
    canRaise=true ∧ (∀ n, s.scaledAt n≤a.scaledAt n) ∧
      ∃ n, s.scaledAt n<a.scaledAt n := by rw [raised,allBases,witness]

theorem crossing (v s a canRaise) : compare v s a canRaise=.crossing ↔
    canRaise=true ∧ (∃ n, a.scaledAt n<s.scaledAt n) ∧
      ∃ n, s.scaledAt n<a.scaledAt n := by rw [crossed,witness,witness]

theorem silent (v s a canRaise) : compare v s a canRaise=.reductionOpen ↔
    v=.citation ∧ (∀ n, a.scaledAt n≤s.scaledAt n) ∧
      ∃ n, a.scaledAt n<s.scaledAt n := by rw [reduced,allBases,witness]

theorem equality (a b : Tariff) :
    a.boundedBy b=true ∧ b.boundedBy a=true ↔ ∀ n, a.scaledAt n=b.scaledAt n := by
  rw [allBases,allBases]
  exact ⟨fun p n => Nat.le_antisymm (p.1 n) (p.2 n),
    fun h => ⟨fun n => Nat.le_of_eq (h n),fun n => Nat.le_of_eq (h n).symm⟩⟩

namespace Tests
def fee : Tariff := ⟨5,0,none⟩
def variableRate : Tariff := ⟨0,100,none⟩
def stopAtTwo : Tariff := ⟨0,3000,some 2⟩
def small : Tariff := ⟨0,2900,none⟩
def startsAtOne : Tariff := ⟨1,1400,none⟩
theorem swap :
    fee.scaledAt 500=variableRate.scaledAt 500 ∧
    variableRate.scaledAt 499<fee.scaledAt 499 ∧ fee.scaledAt 501<variableRate.scaledAt 501 ∧
    compare .author fee variableRate true=.crossing ∧
    compare .citation fee variableRate false=floor fee ∧
    compare .author fee ⟨6,0,none⟩ true=higher ⟨6,0,none⟩ ∧
    compare .citation fee ⟨4,0,none⟩ true=.reductionOpen ∧
    compare .author fee ⟨4,0,none⟩ true=floor fee := by decide

theorem distinct : (∀ n, (Tariff.mk 9 100 (some 5)).scaledAt n=fee.scaledAt n) ∧
    Tariff.mk 9 100 (some 5)≠fee := ⟨(equality ..).mp (by decide),by decide⟩

theorem bothPoints :
    last 0 3000 2=6 ∧ stopAtTwo.scaledAt 0=small.scaledAt 0 ∧
    small.scaledAt 6<stopAtTwo.scaledAt 6 ∧ stopAtTwo.scaledAt 7<small.scaledAt 7 ∧
    stopAtTwo.boundedBy small=false ∧
    stopAtTwo.scaledAt 0<startsAtOne.scaledAt 0 ∧
    stopAtTwo.scaledAt 6<startsAtOne.scaledAt 6 ∧ startsAtOne.scaledAt 7<stopAtTwo.scaledAt 7 ∧
    stopAtTwo.boundedBy startsAtOne=false ∧
    variableRate.boundedBy ⟨1000,100,some 10000⟩=false := by decide
end Tests
end Dogma.Forfeit.Law.Schedule
