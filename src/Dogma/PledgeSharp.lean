import Dogma.PledgeReview
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral

def possibleCash (z : Result) (g : Scope) (n : Nat) :=
  min (g.maximum-z.held) (n-z.held)

theorem fixed (z g n r) (c : Covered z g r.interest)
    (h : Feasible .allClaims z n r) :
    r.toOld=min n r.interest.old ∧
    r.toNew=(if r.interest.old=z.held then possibleCash z g n else 0) := by
  obtain ⟨_,_,a,_,m,_⟩ := c
  have e := (distribution ..).mpr h
  have k := congrArg Sale.toOld e
  have j := congrArg Sale.toNew e
  simp only [distribute,possibleCash,true_and] at k j ⊢
  refine ⟨k.symm,?_⟩
  split at j <;> split <;> omega

theorem fullValue (z g n r v) (c : Covered z g r.interest)
    (h : Feasible v z n r) (whole : g.maximum=z.held+z.successor.units) :
    r.toOld=min n z.held ∧ r.toNew=min z.successor.units (n-z.held) := by
  obtain ⟨u,w,_⟩ := fullCover _ _ _ ((extent_iff ..).mpr c) whole
  have e := (distribution ..).mpr h
  have k := congrArg Sale.toOld e
  have j := congrArg Sale.toNew e
  simp only [distribute,u,w] at k j
  split at j <;> omega

def Right (b : Case) (z : Result) (g : Scope) :=
  titleOf b=some z ∧ clause b .security=some true ∧ other b g=true ∧
    z.terms.security=some g.lien.id ∧ z.successor.key=g.lien.secured ∧
    g.maximum≤z.held+z.successor.units

theorem positive_iff (b g n k) (pos : 0<k) :
    (∃ r ∈ quotes b g .allClaims n, r.toNew=k) ↔
    ∃ z, Right b z g ∧ (g.assigned=none ∨ g.assigned=some (g.maximum-z.held)) ∧
      k=possibleCash z g n := by
  constructor
  · rintro ⟨r,h,e⟩
    obtain ⟨z,t,s,o,c,f⟩ := (quoted ..).mp h
    have x := (fixed z g n r c f).2
    obtain ⟨i,j,_,d,m,v⟩ := c
    split at x
    · rename_i y
      refine ⟨z,⟨t,s,o,i,j,by omega⟩,?_,by omega⟩
      cases p : g.assigned with
      | none => exact .inl rfl
      | some u => specialize v _ p;right;congr 1;omega
    · omega
  · rintro ⟨z,⟨t,s,o,i,j,d⟩,a,rfl⟩
    let p : Interest := ⟨z.held,g.maximum-z.held⟩
    have y : z.held<g.maximum := by unfold possibleCash at pos;omega
    have c : Covered z g p := by
      refine ⟨i,j,Nat.le_refl _,?_,?_,?_⟩
      · simp only [p];omega
      · simp only [p];omega
      · rcases a with a|a <;> simp [a,p]
    let r := distribute .allClaims z n p
    have h : Feasible .allClaims z n r := (distribution ..).mp rfl
    refine ⟨r,(quoted ..).mpr ⟨z,t,s,o,c,h⟩,?_⟩
    exact ((fixed z g n r c h).2).trans (if_pos (show r.interest.old=z.held from rfl))

theorem onlyTwo (b g n z) (ok : titleOf b=some z) :
    ∀ r ∈ quotes b g .allClaims n, r.toNew=0 ∨ r.toNew=possibleCash z g n := by
  intro r e
  obtain ⟨y,t,_,_,c,f⟩ := (quoted ..).mp e
  rw [ok] at t
  cases t
  rw [(fixed _ _ _ _ c f).2]
  split <;> simp

end Dogma.Personal.Transfer.Collateral
