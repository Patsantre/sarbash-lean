import Dogma.Third




set_option autoImplicit false
namespace Dogma.Third.Ways

def cited (c : Arrangement) (gs : List (Item Grant)) (p d : Person)
    (atTime : Moment) (kind : Source) : Option (List (Item Grant)) :=
  if c.left != c.right && Trace.ordered gs then
    some ((Trace.snapshot gs c.key atTime).filter (fun g =>
      g.what.basis == kind && towards c [g] p d))
  else none

theorem cited_iff (c : Arrangement) (gs : List (Item Grant)) (p d : Person)
    (t : Moment) (s : Source) (g : Item Grant) :
    (∃ ys, cited c gs p d t s = some ys ∧ g ∈ ys) ↔
    c.left ≠ c.right ∧ Trace.Admissible gs ∧ g ∈ gs ∧
    (g.time.day < t.day ∨ g.time.day = t.day ∧ g.time.pos ≤ t.pos) ∧
    g.what.basis = s ∧ p ≠ c.left ∧ p ≠ c.right ∧ Designated c p d g := by
  simp only [cited,Bool.and_eq_true,bne_iff_ne,Trace.ordered_iff]
  split
  · rename_i h
    simp only [Bool.and_eq_true,bne_iff_ne,Trace.ordered_iff] at h
    simp only [Option.some.injEq, exists_eq_left']
    simp [h.1,h.2,List.mem_filter,Trace.snapshot_iff,towards,stranger,aim_iff,Designated,and_assoc,
      and_left_comm,and_comm]
  · rename_i h
    simp only [Bool.and_eq_true,bne_iff_ne,Trace.ordered_iff,not_and] at h
    by_cases a : c.left ≠ c.right
    · simp [h a]
    · simp [a]

def directions : Targets → Bool × Bool
  | .left => (true,false)
  | .right => (false,true)
  | .both => (true,true)


theorem every_way (c : Arrangement) (p : Person) (s : Source) (t : Targets)
    (a : c.left ≠ c.right) (b : p ≠ c.left) (e : p ≠ c.right) :
    ∃ g : Item Grant, Trace.Admissible [g] ∧ g.what.basis = s ∧
      g.what.targets = t ∧ g.deal = c.key ∧ g.what.recipient = p ∧
      interests c [g] p = directions t := by
  refine ⟨⟨1,c.key,⟨1,0⟩,⟨s,p,t⟩⟩,(Trace.ordered_iff _).mp rfl,rfl,rfl,rfl,rfl,?_⟩
  cases t <;> simp [interests,towards,stranger,aim,directions,b,e,a,Ne.symm a]

def first := employee .agreement .right
def extra : Item Grant := ⟨3,7,⟨2,2⟩,⟨.otherAct,30,.both⟩⟩
def record := [first,extra]

theorem two_provisions :
    cited coverage record 30 20 ⟨2,0⟩ .agreement = some [] ∧
    cited coverage record 30 20 ⟨2,1⟩ .agreement = some [first] ∧
    cited coverage record 30 20 ⟨2,1⟩ .otherAct = some [] ∧
    cited coverage record 30 10 ⟨2,2⟩ .agreement = some [] ∧
    cited coverage record 30 10 ⟨2,2⟩ .otherAct = some [extra] ∧
    cited coverage record 30 20 ⟨2,2⟩ .otherAct = some [extra] ∧
    cited coverage record 30 20 ⟨2,2⟩ .agreement = some [first] ∧
    cited coverage record 31 20 ⟨2,2⟩ .agreement = some [] ∧
    cited coverage [extra,first] 30 20 ⟨2,2⟩ .agreement = none ∧
    cited {coverage with left := 20} record 30 20 ⟨2,2⟩ .agreement = none := by decide

end Dogma.Third.Ways
