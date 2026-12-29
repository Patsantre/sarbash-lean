import Dogma.RoutingLossTests


set_option autoImplicit false
namespace Dogma.RoutingLoss.Tests
def hop := send 74 98 97 61 ⟨4,4⟩
def last (t : Moment) := send 75 97 20 61 t
def across (t : Moment) := story [pass,part,hop,last t]
def foreignLast : Origin := fun e => if e.uid = 75 then none else same e
theorem clearAt :
    view (across deadline) = some (0,none,none) ∧
    view (across ⟨5,1⟩) = some (0,none,some 9) ∧
    view (across ⟨5,1⟩) deadline = some (61,some 61,none) ∧
    view (across deadline) review foreignLast = some (61,some 61,some 9) ∧
    view (story [pass,part,{hop with what := {hop.what with units := 60}},last deadline]) =
      none := by
  repeat' first | apply And.intro | rfl
end Dogma.RoutingLoss.Tests
