import Dogma.JointOrigins
set_option autoImplicit false
namespace Dogma.Plural.JointDuty

def ask (r : Reasons) (n : Nat) :=
  (limit .externalBasis house .payers r none 10).map (fun cap =>
    [(determined house .payers r).toNat,cap,(tryPart r house.face cap n).toNat])

theorem ask_iff (r : Reasons) (n : Nat) :
    ask r n = some [(applies r).toNat,if applies r then 100 else 50,
        (decide (0 < n ∧ n ≤ (if applies r then 100 else 50) ∧
          (r.indivisible = false ∨ n = 100))).toNat] := by
  have d : determined house .payers r = applies r := by
    change (true && applies r) = _; simp
  have m : ∀ (k : Nat), tryPart r house.face k n =
      decide (0 < n ∧ n ≤ k ∧ (r.indivisible = false ∨ n = 100)) := by
    intro k
    apply Bool.eq_iff_iff.mpr
    simp [tryPart_iff,show house.face = 100 from rfl]
  simp only [ask,limit,d,m]
  cases applies r <;> rfl

def businessFile := {bothSides with face:=100}
def ceiling (s : SideKind) (b : Bool) :=
  limit .externalBasis businessFile s {enterprise:=true,displaced:=b} none (businessFile.side s).one
def reach (d k : Evidence) := d.options.bind (fun x => k.options.bind (fun y =>
  (ceiling .payers x).toList.bind (fun i => (ceiling .holders y).toList.map (fun j => [i,j,100]))))

theorem cap (s : SideKind) (b : Bool) :
    ceiling s b = some (if b then 50 else 100) := by cases s <;> cases b <;> decide

theorem reach_iff (d k : Evidence) (r : List Nat) :
    r ∈ reach d k ↔ ∃ x y, d.allows x = true ∧ k.allows y = true ∧
      r = [if x then 50 else 100,if y then 50 else 100,100] := by
  simp [reach,Joint.collect,Evidence.option_iff,cap]

theorem unknowable :
    reach .unknown .yes = [[100,50,100],[50,50,100]] ∧
    reach .no .unknown = [[100,100,100],[100,50,100]] ∧
    reach .unknown .unknown = [[100,100,100],[100,50,100],[50,100,100],[50,50,100]] ∧
    reach .conflict .no = [] ∧
    ask {agreed:=true,displaced:=true} 80 = some [1,100,1] ∧
    ask {indivisible:=true} 80 = some [1,100,0] := by decide

end Dogma.Plural.JointDuty
