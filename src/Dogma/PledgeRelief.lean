import Dogma.PledgeCompare
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Damage

structure ResultLine where
  before : Sale
  after : Sale
  waived : Bool
  qualifies : Bool
  reduction : Nat
  payable : Nat
  deriving Repr, DecidableEq

def reduction (l : Lost.Reading) (x : Lost.Link) (r s : Sale) :=
  if Lost.right l x then r.toNew-s.toNew else 0

def line (l : Lost.Reading) (i : Input) (r s : Sale) :=
  let a := reduction l i.facts r s
  ResultLine.mk r s (i.facts.waived && !Lost.void l i.facts) (Lost.right l i.facts) a
    (i.file.payment.paid.attributed-a)

def compare (w : From) (l : Lost.Reading) (i : Input) (v : Test) :=
  (pairs w i v).map fun a => line l i a.1 a.2

theorem compare_iff (w l i v y) :
    y ∈ compare w l i v ↔
    (∃ z, Paired w i v z y.before y.after) ∧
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

theorem release_iff (w l i v y) (h : y ∈ compare w l i v) (n : Nat) (pos : 0<n) :
    y.reduction=n ↔
      i.facts.event≠.market ∧
      (i.facts.affectedByK=true ∨ (i.facts.event=.ended ∧ l.causeForEnd=false)) ∧
      (i.facts.waived=false ∨ Lost.void l i.facts=true) ∧ y.after.toNew+n=y.before.toNew := by
  obtain ⟨⟨z,⟨_,e,_⟩,_⟩,_,a,c,_⟩ := (compare_iff ..).mp h
  have t := e.2.2.2.2.2.2.2.2.2.2
  have u : Lost.right l i.facts=true ↔
      i.facts.event≠.market ∧
      (i.facts.affectedByK=true ∨ (i.facts.event=.ended ∧ l.causeForEnd=false)) ∧
      (i.facts.waived=false ∨ Lost.void l i.facts=true) := by
    cases m : i.facts.event <;> simp [Lost.right,Lost.live,m,t,Bool.or_eq_true,or_comm]
  rw [c,a]
  by_cases q : Lost.right l i.facts=true
  · obtain ⟨a,b,d⟩ := u.mp q
    rw [if_pos q]
    constructor
    · exact fun _ => ⟨a,b,d,by omega⟩
    · rintro ⟨_,_,_,eq⟩;omega
  · rw [if_neg q]
    exact iff_of_false (by omega) (fun k => q (u.mpr ⟨k.1,k.2.1,k.2.2.1⟩))

theorem limit (w l i v y) (h : y ∈ compare w l i v) :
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

theorem noShift (w l i v y) (h : y ∈ compare w l i v)
    (same : i.now.maximum=i.old.maximum) :
    y.after.interest=y.before.interest := by
  obtain ⟨⟨_,_,_,_,_,_,c,_,d,_,k,m⟩,_⟩ := (compare_iff ..).mp h
  have x := c.2.2.2.2.1
  have t := d.2.2.2.2.1
  have eq : y.after.interest.old=y.before.interest.old ∧
      y.after.interest.fresh=y.before.interest.fresh := by omega
  exact (show ∀ a b : Interest, a.old=b.old ∧ a.fresh=b.fresh → a=b from by
    rintro ⟨_,_⟩ ⟨_,_⟩ ⟨rfl,rfl⟩; rfl) _ _ eq

end Dogma.Personal.Transfer.Collateral.Damage
