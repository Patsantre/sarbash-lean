import Dogma.AstreinteClock
set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Act

def move (r : Record) (d : Nat) :=
  {r with x:={r.x with case:={r.x.case with start:=d}}}

theorem noFee (p c r t d) (h : r.award=0) :
    usable p c (move r d) t=usable p c r t ∧
    observe p c (move r d) t=observe p c r t ∧
    due (move r d) t=0 ∧
    test p c (move r d).x 0=test p c r.x 0 := by
  have u : usable p c (move r d) t=usable p c r t := by
    simp [usable,move,h,allowed]
    rfl
  refine ⟨u,?_,by simp [due,move,h],?_⟩
  · simp only [observe,u]
    have a : due (move r d) t=due r t := by simp [due,move,h]
    rw [a]
    rfl
  · simp [test,allowed]
    rfl

theorem stillOpen (p c r t d xs) (h : r.award=0) :
    statement p c (move r d) t xs=statement p c r t xs := by
  have pay (k) : duty (move r d) k=duty r k := by simp [duty,due,move,h]
  have bill (k) : due (move r d) k=due r k := by simp [due,move,h]
  have u := (noFee p c r t d h).1
  simp only [statement,u,sound,pay,bill]
  rfl

theorem execution (r : Record) (y : Receipt) (a : fulfills r y=true) (b : y.mode=.enforced) :
    ∃ d u, r.effective=some d ∧ r.forceAfter=some u ∧
      d.through u=true ∧ u.earlier y.e.time=true := by
  obtain ⟨_,_,_,_,k⟩ := (receipt ..).mp a
  exact k.resolve_left (by simp [b])

namespace Tests
open Trials (reading)
open Choice.Tests (file ruling)

def noMoney (effective : Moment) (d : Nat) (v : Option Receipt := none) : Record :=
  ⟨{file with case:={ruling with start:=d,motion:=none}},0,some effective,v,none⟩
def forced (d : Nat) := {noMoney ⟨8,4⟩ d (some (gave 10 4 .enforced)) with forceAfter:=some ⟨9,0⟩}

theorem grace :
    hear (noMoney ⟨10,1⟩ 9)=some (true,true,none,0) ∧
    hear (noMoney ⟨10,1⟩ 12)=some (true,true,none,0) ∧
    hear (noMoney ⟨10,1⟩ 1)=some (true,true,none,0) ∧
    hear (forced 9)=some (true,false,some .enforced,0) ∧
    hear (forced 12)=some (true,false,some .enforced,0) ∧
    hear {forced 9 with forceAfter:=some ⟨12,0⟩}=none ∧
    hear {forced 9 with forceAfter:=none}=none ∧
    hear {forced 9 with forceAfter:=some ⟨8,3⟩}=none ∧
    hear {forced 9 with forceAfter:=some ⟨10,4⟩}=none ∧
    hear {forced 9 with forceAfter:=some ⟨10,3⟩}=some (true,false,some .enforced,0) ∧
    test reading .principles (noMoney ⟨10,1⟩ 1).x 0=.eligible true ∧
    test reading .principles (noMoney ⟨10,1⟩ 1).x 11=.badTerm := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Redress.Nature.Choice.Act
