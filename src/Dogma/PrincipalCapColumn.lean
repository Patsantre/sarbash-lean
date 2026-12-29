import Dogma.PrincipalCapTests
set_option autoImplicit false
namespace Dogma.Personal.Routes.JointPrincipal.Caption.PrincipalCap



theorem refusalGap {f r t es z} (ok : evaluate f r t es=some z) (x y : Parts)
    (both : Both f r z x y) :
    (report f r z).window.collect x y=false ↔
      (report f r z).window.due.capital < x.capital+y.capital ∨
      (report f r z).window.due.interest < x.interest+y.interest := by
  have allowed := ((joint_iff ..).mp ((jointQuery ok x y).mpr both)).2.2
  change under y (report f r z).window.exposed ∧ y.total ≤ (report f r z).window.limitLeft at allowed
  rw [Bool.eq_false_iff,Ne,collect_iff]
  simp only [allowed.1,allowed.2,and_true]
  omega




theorem entire {f r t es z} (ok : evaluate f r t es=some z)
    (pos : 0 < (report f r z).window.due.total)
    (y : Parts) (valid : May f r z .surety y) :
    Both f r z (report f r z).window.due y ∧
    (report f r z).window.collect (report f r z).window.due y=false := by
  have d : May f r z .debtor (report f r z).window.due := by
    rw [may_iff ok]
    rw [←window_eq ok]
    exact ⟨pos,Nat.le_refl _,Nat.le_refl _⟩
  have h := (jointChoice ok _ _).mpr ⟨d,valid⟩
  refine ⟨h,?_⟩
  have p := ((joint_iff ..).mp ((jointQuery ok _ _).mpr h)).2.1
  apply Bool.eq_false_iff.mpr
  intro k
  have e := (combined _ _ _ k).1
  omega

namespace Cases
set_option maxRecDepth 22000
set_option maxHeartbeats 3500000
def test (y : Parts) := (start big given).map fun a =>
  let x : Parts := ⟨70,0⟩
  (a.window.joint x y,a.window.collect x y,x.total+y.total,a.jointLimit)
theorem sameTotal :
    test ⟨1,0⟩=some (true,false,71,100) ∧
    test ⟨0,1⟩=some (true,true,71,100) := by
  exact ⟨rfl,rfl⟩
end Cases
end Dogma.Personal.Routes.JointPrincipal.Caption.PrincipalCap
