import Dogma.WaitCommon



set_option autoImplicit false
namespace Dogma.Cession.Mail.WithoutLetter.Common.Original
open Outcomes Bank.Remainder

abbrev Series := List (Item Action)

def smaller (deal : Nat) (t : Moment) : Series → Nat → Bool
  | [],n => decide (0 < n)
  | ⟨_,_,_,.pass ..⟩ :: _,_ => false
  | ⟨_,k,z,.pay d⟩ :: xs,n =>
    k == deal && z.through t && smaller deal t xs (n - d.units)

inductive Partial (deal : Nat) (t : Moment) : Series → Nat → Prop
  | nil {n} : 0 < n → Partial deal t [] n
  | cons {i} {z : Moment} {d : Delivery} {xs n} : z.through t = true → Partial deal t xs (n - d.units) →
      Partial deal t (⟨i,deal,z,.pay d⟩ :: xs) n

theorem smaller_iff (k t xs n) : smaller k t xs n = true ↔ Partial k t xs n := by
  induction xs generalizing n with
  | nil =>
    simp only [smaller,decide_eq_true_eq]
    exact ⟨.nil,by intro h;cases h;assumption⟩
  | cons a xs ih =>
    obtain ⟨i,j,z,w⟩ := a
    cases w with
    | pass => exact iff_of_false (by simp [smaller]) (by intro h;cases h)
    | pay d =>
      simp only [smaller,Bool.and_eq_true,beq_iff_eq,ih]
      refine ⟨?_,?_⟩
      · rintro ⟨⟨rfl,l⟩,k⟩;exact .cons l k
      · intro g;cases g;exact ⟨⟨rfl,by assumption⟩,by assumption⟩

theorem mono {k t xs n r} (h : Partial k t xs n) (le : n ≤ r) : Partial k t xs r := by
  induction h generalizing r with
  | nil q => exact .nil (by omega)
  | cons q _ ih => exact .cons q (ih (by omega))

theorem before {b m t} {u : Moment} (h : ConsistentDates b m t) (g : u.through t = true) :
    ConsistentDates b m u := by
  intro l a c d w r
  apply h l a c d w
  rw [Moment.through_iff] at r g ⊢
  omega



theorem stays {k t xs n} (h : Partial k t xs n) (b : Box) (p : Schedule)
    (u : Book) (deal : u.state.current.b.deal = k) (cash : n ≤ u.state.current.b.units)
    (dates : ∀ m ∈ u.state.history, ConsistentDates b m t) :
    ∃ v, play b p (some u) xs = some v ∧ v.state.history = u.state.history ∧
      v.state.current.terms = u.state.current.terms ∧
      (∃ a, v.state.current.b = {u.state.current.b with units:=a} ∧ 0 < a) := by
  induction h generalizing u with
  | nil h =>
    exact ⟨u,rfl,rfl,rfl,u.state.current.b.units,rfl,Nat.lt_of_lt_of_le h cash⟩
  | @cons i z d xs n time _ ih =>
    let y := Item.mk i k z d
    let a := Outcomes.append u y (consume (p z) u.state y)
    have datesNow : datesIn b z u.state.history = true :=
      (chainDates ..).mpr fun m j => before (dates m j) time
    have step : stage b (p z) u ⟨i,k,z,.pay d⟩ = some a := by
      simp only [stage,deal,bne_self_eq_false,datesNow]
      rfl
    have lower : n - d.units ≤ a.state.current.b.units := by
      change n - d.units ≤ u.state.current.b.units - discharge (p z) u.state y
      unfold discharge
      change n - d.units ≤ u.state.current.b.units - (if _ then min _ d.units else _)
      apply Nat.le_trans (Nat.sub_le_sub_right cash d.units)
      apply Nat.sub_le_sub_left
      split
      · exact Nat.min_le_right ..
      · exact Nat.zero_le _
    obtain ⟨v,e,j,c,q,r,l⟩ := ih a deal lower dates
    exact ⟨v,by simp only [play,Option.bind,step,e],j,c,q,r,l⟩

end Dogma.Cession.Mail.WithoutLetter.Common.Original
