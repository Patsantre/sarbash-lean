import Dogma.TariffComparison


set_option autoImplicit false
namespace Dogma.Forfeit.Law.Schedule.Tail
open Obligations.Penalty (Tariff Violations)
def start (a : Tariff) (k : Nat) : Tariff :=
  ⟨a.fine*10000+k*a.dailyBps,a.dailyBps*10000,a.totalCap.map (·*10000)⟩

theorem shifted (a : Tariff) (k n : Nat) :
    (start a k).scaledAt n=a.scaledAt (k+n)*10000 := by
  have mult (x y : Nat) : min x y*10000=min (x*10000) (y*10000) := by omega
  cases z : a.totalCap <;>
    simp [start,Tariff.scaledAt,z,Option.elim,mult,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

def within (k : Nat) (a b : Tariff) := (start a k).boundedBy (start b k)
theorem upper (k a b) : within k a b=true ↔ ∀ n, k≤n → a.scaledAt n≤b.scaledAt n := by
  rw [within,allBases]
  constructor
  · intro h n g
    have e := h (n-k)
    rw [shifted,shifted,Nat.add_sub_of_le g] at e
    omega
  · intro h n
    rw [shifted,shifted]
    exact Nat.mul_le_mul_right _ (h (k+n) (by omega))

def rise (k : Nat) (a b : Tariff) := within k a b && !within k b a
theorem strict (k a b) : rise k a b=true ↔
    (∀ n, k≤n → a.scaledAt n≤b.scaledAt n) ∧ ∃ n, k≤n ∧ a.scaledAt n<b.scaledAt n := by
  simp only [rise,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,upper]
  apply and_congr_right; intro _
  constructor
  · intro h
    apply Classical.byContradiction;intro z
    exact h (fun n g => Nat.le_of_not_lt (fun p => z ⟨n,g,p⟩))
  · rintro ⟨n,g,p⟩ h
    exact Nat.not_lt_of_ge (h n g) p

theorem actual (s : Violations) (a b : Tariff) :
    due a s<due b s ↔ s.occurred=true ∧ a.scaledAt s.baseSum<b.scaledAt s.baseSum := by
  cases e : s.occurred <;> simp [due,e]

theorem single (s a b k) (h : within k a b=true) (p : k≤s.baseSum) :
    due a s≤due b s := by
  cases e : s.occurred <;> simp [due,e,(upper ..).mp h s.baseSum p]

def limit : Tariff := ⟨0,10000,some 1⟩
def one : Tariff := ⟨1,0,none⟩
theorem zeroOnly :
    rise 0 limit one=true ∧ rise 1 limit one=false ∧
    compare .author limit one true=higher one ∧
    (∀ n, 0<n → limit.scaledAt n=one.scaledAt n) ∧
    due limit ⟨false,0⟩=due one ⟨false,0⟩ ∧ due limit ⟨true,0⟩<due one ⟨true,0⟩ := by
  refine ⟨by decide,by decide,by decide,?_,by decide,by decide⟩
  intro n h
  exact Nat.le_antisymm ((upper 1 limit one).mp (by decide) n h)
    ((upper 1 one limit).mp (by decide) n h)
theorem crossover :
    within 500 Tests.fee Tests.variableRate=true ∧ within 499 Tests.fee Tests.variableRate=false ∧
    rise 500 Tests.fee Tests.variableRate=true ∧
    due Tests.fee ⟨true,500⟩=due Tests.variableRate ⟨true,500⟩ ∧
    due Tests.fee ⟨true,501⟩<due Tests.variableRate ⟨true,501⟩ := by decide
end Dogma.Forfeit.Law.Schedule.Tail
