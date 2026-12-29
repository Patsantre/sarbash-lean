import Dogma.PledgeShare
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral
open Competition

inductive Test where
  | allClaims
  | securedOnly
  deriving Repr, DecidableEq



structure Sale where
  interest : Interest
  toOld : Nat
  toNew : Nat
  unused : Nat
  deriving Repr, DecidableEq

def distribute (v : Test) (z : Result) (value : Nat) (a : Interest) : Sale :=
  let k := min value a.old
  let p := if v=.allClaims ∧ k<z.held then 0 else min (value-k) a.fresh
  ⟨a,k,p,value-(k+p)⟩

def Feasible (v : Test) (z : Result) (n : Nat) (r : Sale) :=
  r.toOld≤r.interest.old ∧ r.toNew≤r.interest.fresh ∧
  r.toOld+r.toNew+r.unused=n ∧
  (r.toOld<r.interest.old → r.toNew=0 ∧ r.unused=0) ∧
  (v=.allClaims → r.toOld<z.held → r.toNew=0) ∧
  (0<r.unused → r.toNew<r.interest.fresh → v=.allClaims ∧ r.toOld<z.held)

theorem distribution (v z n r) : distribute v z n r.interest=r ↔ Feasible v z n r := by
  cases r
  cases v <;> simp [distribute,Feasible]
  all_goals (repeat' split) <;> omega

theorem noHarm (z n a) (g) (ok : a ∈ interests z g) :
    let r := distribute .allClaims z n a
    r.toOld≤z.held ∧ r.toNew≤z.successor.units ∧ r.toOld+r.toNew≤n ∧
    r.toOld+r.toNew≤g.maximum ∧ (0<r.toNew → r.toOld=z.held) := by
  obtain ⟨_,_,x,y,s,_⟩ := (extent_iff ..).mp ok
  simp [distribute]
  split <;> omega

theorem previous (z n a g) (ok : a ∈ interests z g)
    (all : g.maximum=z.held+z.successor.units) (v : Test) (w : Rank.FreeRule) (x : Award) :
    x ∈ Rank.field w .pledge ⟨z.held,z.successor.units⟩ n ↔
      x=⟨(distribute v z n a).toOld,(distribute v z n a).toNew⟩ := by
  obtain ⟨k,p,_⟩ := fullCover z g a ok all
  rw [Rank.pledge,eq_comm]
  cases x
  simp only [first,distribute,k,p,Award.mk.injEq]
  split <;> omega

theorem divergence (z n a) :
    distribute .allClaims z n a ≠ distribute .securedOnly z n a ↔
    a.old<z.held ∧ a.old<n ∧ 0<a.fresh := by
  simp [distribute]
  split <;> omega

theorem noSecond (v z n r) (ok : Feasible v z n r) :
    r.toOld+r.toNew+r.unused=n ∧
    (0<r.toNew → r.toOld=r.interest.old) ∧
    (r.toOld=n → r.toNew=0) := by
  obtain ⟨x,_,s,p,_⟩ := ok
  exact ⟨s,by omega,by omega⟩

end Dogma.Personal.Transfer.Collateral
