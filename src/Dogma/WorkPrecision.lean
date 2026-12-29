import Dogma.WorkCause


set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 17000
namespace Dogma.Forfeit.Court.Work
open Redress

def small (m : Shared.Motion) (s bound : Nat) :=
  m == .must && decide (s ≤ 1 ∨ bound = 0)

theorem small_iff (m s b) : small m s b = true ↔
    ¬ ∃ a, Shared.Valid m s 0 a ∧ s-a ≤ b := by
  cases m <;> simp [small,Shared.Valid]
  · exact ⟨s, by omega⟩
  · exact ⟨s, by omega⟩
  constructor
  · intro c a _p q r; omega
  · intro f
    by_cases h : s ≤ 1
    · exact Or.inl h
    · have := f (s-1) (by omega) (by omega) (by omega)
      omega

def needsFiner (x : Case) (n g s : Nat) :=
  decide (g%10000 ≠ 0 ∨ s%10000 ≠ 0) ||
    small (role x true n (s/10000)) (s/10000) (room x n)

def resolution (k : Covenant) (x : Case) (e : Proofs) (n a : Nat) : Option Bool := do
  if !(heard k x e n a) then none else
    let g ← atRate x false 100 n
    let s ← atRate x true 100 n
    some (needsFiner x n g s)

theorem finer_iff (k x e n a) :
    resolution k x e n a = some true ↔
      heard k x e n a = true ∧ ∃ g s, atRate x false 100 n = some g ∧
        atRate x true 100 n = some s ∧
        (g%10000 ≠ 0 ∨ s%10000 ≠ 0 ∨ ¬ ∃ d,
          Shared.Valid (role x true n (s/10000)) (s/10000) 0 d ∧ s/10000-d ≤ room x n) := by
  cases u : heard k x e n a <;> cases y : atRate x false 100 n <;>
    cases j : atRate x true 100 n <;>
    simp [resolution,u,y,j,bind,Option.bind,needsFiner,small_iff,or_assoc]

theorem precision {k x e n a r z} (h : hear k x e n a r = some z) :
    resolution k x e n a = some false := by
  obtain ⟨u,g,s,y,j,v,w,b,hc⟩ := (heard_iff ..).mp h
  obtain ⟨_,_,p,_⟩ := (Work.exact ..).mp hc
  have fine : small (role x true n (s/10000)) (s/10000) (room x n) = false := by
    exact Bool.eq_false_iff.mpr (fun f => (small_iff ..).mp f ⟨a,p,b⟩)
  simp [resolution,u,y,j,bind,Option.bind,needsFiner,v,w,fine]

theorem cannot {k x e n a} (h : resolution k x e n a = some true) (r : Nat) :
    hear k x e n a r = none := by
  cases f : hear k x e n a r with
  | none => rfl
  | some z => have p := precision f; rw [h] at p; contradiction

namespace Trials
open Redress.Fault.Trials (day)
def halves (q : Nat) :=
  {job with paid:=day 7, otherCause:=true,sharedDays:=[4],price:={job.price with units:=q}}
def termsFor (x : Case) := {written with price:=x.price}
def penny := {halves 100 with paid:=day 4,sharedDays:=[3]}

theorem unitTest :
    rawRoom (halves 50) 6 = 5000 ∧ room (halves 50) 6 = 0 ∧
    role (halves 50) true 6 2=.must ∧ role (halves 100) true 6 4=.must ∧
    resolution (termsFor (halves 50)) (halves 50) (report false) 6 2 = some true ∧
    hear (termsFor (halves 50)) (halves 50) (report false) 6 2 2=none ∧
    resolution (termsFor (halves 100)) (halves 100) (report false) 6 3 = some false ∧
    hear (termsFor (halves 100)) (halves 100) (report false) 6 4 4=none ∧
    hear (termsFor (halves 100)) (halves 100) (report false) 6 3 3=some ⟨6,2,1,0,3⟩ ∧
    resolution (termsFor penny) penny (report false) 6 1 = some true ∧
    resolution written allDays (report false) 4 0 = some false := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Forfeit.Court.Work
