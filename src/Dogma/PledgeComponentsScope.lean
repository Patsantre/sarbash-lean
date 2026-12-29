import Dogma.PledgeComponents
set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Roll.ByArticle
open Obligations.Surety (Component)

def CoversOnly (m : KeyList) (xs : List Lot) (d : Leaf) (i : Component) :=
  ∀ x ∈ xs, x.id ∈ d.pieces ↔ (x.id,i) ∈ m.labels

theorem paidOn (m xs d i) (h : CoversOnly m xs d i) :
    (portion d xs).fresh = value m i Lot.applied xs := by
  unfold portion
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have next := ih (fun y w => h y (.tail _ w))
    have ok : owns d x = assigned m i x.id := by
      rw [Bool.eq_iff_iff]
      simp only [owns,assigned,decide_eq_true_eq,h x (.head _)]
    cases e : assigned m i x.id <;> simp [value,count,ok,e,next]

theorem correct {b w m r z d v i} (g : chart b w m=some r) (h : r.claim=some z)
    (p : (d,v) ∈ r.collateral) (link : CoversOnly m w.portions d i) :
    v.fresh=paid b i := by
  obtain ⟨a,_,_,_,s⟩ := (coverage b w m z d v).mp ⟨_,g,h,p⟩
  have f := ((count_iff ..).mpr s).2
  exact f.symm.trans ((paidOn m w.portions d i link).trans (a.2.2.2.2 i).2)

def summary (b w m) :=
  (chart b w m).map fun r => (r.finding,r.collateral.map Prod.snd)

theorem giver (b : Case) (w : Book) (m : KeyList) (p q : Person)
    (hp : p≠b.payment.i.surety ∧ p≠b.payment.primary.b.creditor)
    (hq : q≠b.payment.i.surety ∧ q≠b.payment.primary.b.creditor) :
    summary b {w with anchor:=withOwner w.anchor p} m =
    summary b {w with anchor:=withOwner w.anchor q} m := by
  have e := replaceFirst b w p q hp hq
  dsimp only at e
  have h (a) : agrees b {w with anchor:=a} m=agrees b w m := rfl
  cases t : agrees b w m <;> simp [summary,chart,h,t,e.1,e.2]
end Dogma.Personal.Transfer.Collateral.Roll.ByArticle
