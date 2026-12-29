import Dogma.PledgeTwoItems


set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Damage.Assets
def pairs (d : End) (u : Bill) (w : From) (i : Input) (v : Test) : List (Sale × Sale) :=
  match titleOf i.file with
  | none => []
  | some _ =>
    if fits w i d u then
      (available i v true).bind fun r =>
        ((available i v false).filter fun s => decide (Together r s)).map (fun s => (r,s))
    else []

def Paired (d : End) (u : Bill) (w : From) (i : Input) (v : Test) (z : Result) (r s : Sale) :=
  fits w i d u ∧ titleOf i.file=some z ∧
  clause i.file .security=some true ∧ other i.file i.old=true ∧ other i.file i.now=true ∧
  Covered z i.old r.interest ∧ Feasible v z i.facts.old.netSaleProceeds r ∧
  Covered z i.now s.interest ∧ Feasible v z i.facts.now.netSaleProceeds s ∧
  Together r s

theorem pairs_iff (d u w i v r s) :
    (r,s) ∈ pairs d u w i v ↔ ∃ z, Paired d u w i v z r s := by
  cases h : titleOf i.file with
  | none => simp [pairs,h,Paired]
  | some z =>
    by_cases ok : fits w i d u
    · simp only [pairs,h,if_pos ok,Joint.collect,List.mem_map,List.mem_filter,
        decide_eq_true_eq,Prod.mk.injEq]
      constructor
      · rintro ⟨r1,a,s1,⟨b,f⟩,rfl,rfl⟩
        obtain ⟨t,u,k,j,c,p⟩ := (quoted i.file i.old v i.facts.old.netSaleProceeds r1).mp a
        obtain ⟨y,d,_,l,e,q⟩ := (quoted i.file i.now v i.facts.now.netSaleProceeds s1).mp b
        rw [h] at u d
        cases u;cases d
        exact ⟨z,ok,h,k,j,l,c,p,e,q,f⟩
      · rintro ⟨a,_,e,k,j,l,c,p,m,q,f⟩
        rw [h] at e;cases e
        exact ⟨r,(quoted ..).mpr ⟨z,h,k,j,c,p⟩,s,
          ⟨(quoted ..).mpr ⟨z,h,k,l,m,q⟩,f⟩,rfl,rfl⟩
    · simp [pairs,h,ok,Paired]

def compare (d : End) (u : Bill) (w : From) (l : Lost.Reading) (i : Input) (v : Test) :=
  (pairs d u w i v).map fun a => line l i a.1 a.2

theorem compare_iff (d u w l i v y) :
    y ∈ compare d u w l i v ↔
    (∃ z, Paired d u w i v z y.before y.after) ∧
    y.waived=(i.facts.waived && !Lost.void l i.facts) ∧
    y.qualifies=Lost.right l i.facts ∧
    y.reduction=(if y.qualifies then y.before.toNew-y.after.toNew else 0) ∧
    y.payable=i.file.payment.paid.attributed-y.reduction := by
  constructor
  · rintro h
    obtain ⟨⟨r,s⟩,a,rfl⟩ := List.mem_map.mp h
    exact ⟨(pairs_iff ..).mp a,rfl,rfl,rfl,rfl⟩
  · cases y with
    | mk r s a q n p =>
      simp only
      rintro ⟨h,rfl,rfl,rfl,rfl⟩
      exact List.mem_map.mpr ⟨(r,s),(pairs_iff ..).mpr h,rfl⟩


theorem limit (d u w l i v y) (h : y ∈ compare d u w l i v) :
    y.payable+y.reduction=Inheritance.cap i.file ∧
    y.after.toNew≤y.payable ∧ y.reduction≤y.before.toNew ∧
    (y.reduction>0 → y.reduction+y.after.toNew=y.before.toNew) := by
  obtain ⟨⟨z,⟨p,_,_⟩,e,_,_,_,c,f,u,j,_⟩,_,_,a,d⟩ := (compare_iff ..).mp h
  have b := ((ordinary ..).mp p).2.2.2.2
  have k := (Inheritance.bounds _ _ e).1
  have q := c.2.2.2.1
  have t := u.2.2.2.1
  have x := f.2.1
  have g := j.2.1
  split at a <;> omega

theorem noShift (d u w l i v y) (h : y ∈ compare d u w l i v)
    (same : i.now.maximum=i.old.maximum) :
    y.after.interest=y.before.interest := by
  obtain ⟨⟨_,_,_,_,_,_,c,_,d,_,k,m⟩,_⟩ := (compare_iff ..).mp h
  have x := c.2.2.2.2.1
  have t := d.2.2.2.2.1
  have eq : y.after.interest.old=y.before.interest.old ∧
      y.after.interest.fresh=y.before.interest.fresh := by omega
  exact (show ∀ a b : Interest, a.old=b.old ∧ a.fresh=b.fresh → a=b from by
    rintro ⟨_,_⟩ ⟨_,_⟩ ⟨rfl,rfl⟩; rfl) _ _ eq

end Dogma.Personal.Transfer.Collateral.Damage.Assets
