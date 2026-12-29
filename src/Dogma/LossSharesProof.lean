import Dogma.LossShares
set_option autoImplicit false
namespace Dogma.Injury.Restitution.Batch.Shares

theorem complete {v f g s l r b c a d} (w : Allowed v f g b c s l r a d) :
    a.credited + d.credited + a.openAmount + d.openAmount = b.units + c.units ∧
    a.credited + d.credited + a.extra + d.extra +
       amount (independent f g b c) f.entries = purse f.entries ∧
    (a.openAmount=0 ∨ a.extra=0) ∧ (d.openAmount=0 ∨ d.extra=0) := by
  have enough := (certified w).2.1
  obtain ⟨_,_,t,_,⟨ha,la,ea⟩,⟨hd,ld,ed⟩⟩ := w
  have k := (joint_iff ..).mpr t
  have u := (List.all_eq_true ..).mp ((Bool.and_eq_true ..).mp k).2
  have total := split_amount (accepted f b) (accepted g c) (independent f g b c) f.entries u
  change a.credited+a.extra=amount (accepted f b) f.entries-r at la
  change d.credited+d.extra=amount (accepted g c) g.entries+r at ld
  change l+r≤amount (accepted f b) f.entries at enough
  rw [← t.2.2.2.1] at ld
  exact ⟨by omega,by rw [← total]; omega,ea,ed⟩

theorem earlier {v f g s l b c a d} (w : Allowed v f g b c s l 0 a d) :
    inspect v f g=some (a,d) := by
  obtain ⟨p,q,t,_,x,y⟩ := w
  exact (inspect_iff ..).mpr ⟨b,c,p,q,t,x,y⟩

theorem endpoint {v f g s b c a d}
    (h : Fits v f g b c a d) (k : Assignment f g b c s) :
    read v f g s s.paid.what.units 0=some (a,d) := by
  obtain ⟨p,q,t,x,y⟩ := h
  exact (read_iff ..).mpr ⟨b,c,p,q,t,⟨k,rfl⟩,x,y⟩

theorem onlyOne {v f g s l r a d x y}
    (ok : read v f g s l r=some (a,d)) (also : read v f g s x r=some y) :
    l=x ∧ (a,d)=y := by
  obtain ⟨b,c,w⟩ := (read_iff ..).mp ok
  rcases y with ⟨u,t⟩
  obtain ⟨_,_,k⟩ := (read_iff ..).mp also
  have i := (certified w).1
  have j := (certified k).1
  have eq : l=x := Nat.add_right_cancel (i.trans j.symm)
  subst x
  exact ⟨rfl,Option.some.inj (ok.symm.trans also)⟩

private def parts : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: parts n

private theorem positions (j n) : j ∈ parts n ↔ j≤n := by
  induction n with
  | zero => simp [parts]
  | succ n ih => rw [parts,List.mem_cons,ih]; omega



def variants (v f g) (s : Sheet) :=
  (parts s.paid.what.units).map (fun j =>
    (s.paid.what.units-j,j,read v f g s (s.paid.what.units-j) j))

theorem variants_iff (v f g s l r a d) :
    (l,r,some (a,d)) ∈ variants v f g s ↔
    ∃ b c, Allowed v f g b c s l r a d := by
  rw [variants,List.mem_map]
  constructor
  · rintro ⟨n,_,h⟩
    obtain ⟨u,h⟩ := Prod.mk.inj h
    obtain ⟨rfl,e⟩ := Prod.mk.inj h
    rw [← u]
    exact (read_iff ..).mp e
  rintro ⟨b,c,k⟩
  have u := (certified k).1
  have e : s.paid.what.units-r=l := by omega
  exact ⟨r,(positions ..).mpr (by omega),by rw [e,(read_iff ..).mpr ⟨b,c,k⟩]⟩

end Dogma.Injury.Restitution.Batch.Shares
