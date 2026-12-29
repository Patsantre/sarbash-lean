import Dogma.ReplaceWork


set_option autoImplicit false
namespace Dogma.Injury.Replace.Market
def pair (base actual current : Nat) :=
  (gap .buyer (2*base) (actual+current) 0,
   gap .seller (2*base) (base+current) 0)
def floor (base actual a b : Nat) :=
  max (if 0<a then 2*base+a-actual else 0) (base-b)
def fits (base actual a b : Nat) :=
  let v := floor base actual a b
  pair base actual v==(a,b)

theorem bound (o p a b s) (h : pair o p s=(a,b)) :
    floor o p a b≤s ∧ pair o p (floor o p a b)=(a,b) := by
  simp [pair,gap] at h
  unfold floor
  split <;> simp [pair,gap] <;> omega
theorem common (o p a b) : fits o p a b=true ↔ ∃ s, pair o p s=(a,b) := by
  simp [fits]
  exact ⟨fun h => ⟨_,h⟩,fun ⟨_,h⟩ => (bound _ _ _ _ _ h).2⟩

def sheet (ask bid contract : Nat) : List Nat :=
  let a := (pair 100 contract ask).1
  let b := (pair 100 contract bid).2
  let ok := fits 100 contract a b
  [a,b,ok.toNat,if ok then floor 100 contract a b else 0]
theorem together :
    sheet 90 90 130=[20,10,1,90] ∧ sheet 90 89 130=[20,11,0,0] ∧
    sheet 89 90 110=[0,10,1,90] ∧ sheet 90 100 110=[0,0,0,0] ∧
    sheet 100 110 130=[30,0,1,100] := by decide
end Dogma.Injury.Replace.Market
