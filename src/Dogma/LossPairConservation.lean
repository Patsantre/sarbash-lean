import Dogma.LossPair
set_option autoImplicit false
namespace Dogma.Injury.Restitution.Batch
abbrev Wire := Item Delivery

def amount (p : Wire → Bool) (xs : List Wire) :=
  ((xs.filter p).map (fun e => e.what.units)).foldr Nat.add 0

theorem add_one (p e es) :
    amount p (e::es) = (if p e then e.what.units else 0) + amount p es := by
  cases h : p e <;> simp [amount,h]

def purse (xs : List Wire) := (xs.map (fun e => e.what.units)).foldr Nat.add 0

theorem split_amount (p q r : Wire → Bool) (xs)
    (h : ∀ e ∈ xs, one (p e) (q e) (r e) = true) :
    amount p xs + amount q xs + amount r xs = purse xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have a := (one_iff ..).mp (h e (List.mem_cons_self _ _))
    have t := ih (fun m j => h m (List.mem_cons_of_mem _ j))
    rw [add_one,add_one,add_one]
    change _ = e.what.units + purse es
    rw [← t]
    rcases a with ⟨x,y,z⟩ | ⟨x,y,z⟩ | ⟨x,y,z⟩ <;> simp [x,y,z] <;> omega

theorem conserve {v f g b c a d} (h : Fits v f g b c a d) :
    a.credited + d.credited + a.openAmount + d.openAmount = b.units + c.units ∧
    a.credited + d.credited + a.extra + d.extra +
      amount (independent f g b c) f.entries = purse f.entries ∧
    (a.openAmount = 0 ∨ a.extra = 0) ∧ (d.openAmount = 0 ∨ d.extra = 0) := by
  obtain ⟨_,_,w,⟨l,p,y⟩,⟨r,q,z⟩⟩ := h
  have same := w.2.2.2.1
  have k := (joint_iff ..).mpr w
  have u := (List.all_eq_true ..).mp ((Bool.and_eq_true ..).mp k).2
  have total := split_amount (accepted f b) (accepted g c) (independent f g b c) f.entries u
  change a.credited + a.extra = amount (accepted f b) f.entries at p
  change d.credited + d.extra = amount (accepted g c) g.entries at q
  rw [← same] at q
  exact ⟨by omega,by rw [← total]; omega,y,z⟩

theorem residual {v f g b c a d} (h : Fits v f g b c a d) :
    a.openAmount + d.openAmount + purse f.entries =
      b.units + c.units + a.extra + d.extra + amount (independent f g b c) f.entries := by
  obtain ⟨l,r,_⟩ := conserve h
  omega

end Dogma.Injury.Restitution.Batch
