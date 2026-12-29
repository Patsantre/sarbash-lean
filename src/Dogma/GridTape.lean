import Dogma.Matrix



set_option autoImplicit false
namespace Dogma.Plural.Matrix

def posted (t : Moment) (es : List (Item Delivery)) : Grid :=
  let count d k := volume (bothSides.route d k) t es
  ⟨count 10 20,count 10 21,count 11 20,count 11 21⟩

def inspect (t : Moment) (es : List (Item Delivery)) : Option (List Grid) :=
  if Trace.ordered es then some (grids totals (posted t es)) else none

def Explains (t : Moment) (es : List (Item Delivery)) (r : Grid) :=
  Trace.Admissible es ∧ ∃ p : Grid,
    Received (bothSides.route 10 20) t es p.a ∧ Received (bothSides.route 10 21) t es p.b ∧
    Received (bothSides.route 11 20) t es p.c ∧ Received (bothSides.route 11 21) t es p.d ∧
    Licensed totals p r

theorem inspect_iff (t : Moment) (es : List (Item Delivery)) (r : Grid) :
    (∃ rs, inspect t es = some rs ∧ r ∈ rs) ↔ Explains t es r := by
  simp only [inspect,Explains,← received_iff,← Trace.ordered_iff]
  cases Trace.ordered es <;> simp [grid_iff]
  constructor
  · exact fun h => ⟨posted t es,rfl,rfl,rfl,rfl,h⟩
  · rintro ⟨⟨a,b,c,d⟩,rfl,rfl,rfl,rfl,h⟩; exact h

def send (i d k n : Nat) : Item Delivery := ⟨i,17,⟨2,i⟩,⟨7,d,k,.money 1,n⟩⟩
def two (x y : Nat) := [send 1 10 20 x,send 2 11 21 y]

theorem original (x y : Nat) :
    (inspect ⟨2,2⟩ (two x y)).map (List.map Grid.rows) = some (archive x y) := by
  have h : posted ⟨2,2⟩ (two x y) = paid x y := by
    cases x <;> cases y <;> simp [posted,two,volume,send,Bond.direct,File.route,bothSides,
      money,Moment.through,Moment.earlier,paid] <;> decide
  change some ((grids totals (posted ⟨2,2⟩ (two x y))).map Grid.rows) = _
  rw [h]; rfl

theorem boundary :
    amount bothSides .payers (some [(10,3),(11,2)]) 10 = some totals.d1 ∧
    amount bothSides .payers (some [(10,3),(11,2)]) 11 = some totals.d2 ∧
    amount bothSides .holders (some [(20,2),(21,3)]) 20 = some totals.c1 ∧
    amount bothSides .holders (some [(20,2),(21,3)]) 21 = some totals.c2 ∧
    posted ⟨2,1⟩ (two 1 1) = paid 1 0 ∧
    posted ⟨2,2⟩ [send 1 10 21 2,send 2 11 20 1] = ⟨0,2,1,0⟩ ∧
    posted ⟨2,2⟩ [send 1 20 10 1,{send 2 11 20 1 with deal:=18}] = paid 0 0 ∧
    inspect ⟨2,2⟩ [send 1 10 20 1,{send 2 11 21 1 with uid:=1}] = none ∧
    inspect ⟨2,2⟩ (two 3 0) = some [] := by decide

end Dogma.Plural.Matrix
