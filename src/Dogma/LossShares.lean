import Dogma.LossPairConservation




set_option autoImplicit false
namespace Dogma.Injury.Restitution.Batch.Shares

structure Sheet where
  source : Episode
  target : Episode
  paid : Wire
  forRight : Key
  proved : Evidence
  deriving Repr

def Sheet.redirect (s : Sheet) : Wire :=
  {s.paid with what:={s.paid.what with forKey:=s.forRight}}

def verified (f g : File) (b c : Bond) (s : Sheet) :=
  s.source==episode f.impact && s.target==episode g.impact && s.proved==.yes &&
    decide (s.paid ∈ f.entries) && accepted f b s.paid &&
    g.impact.loss.atTime.through s.paid.time && accepted g c s.redirect

def Assignment (f g : File) (b c : Bond) (s : Sheet) :=
  s.source=episode f.impact ∧ s.target=episode g.impact ∧ s.proved=.yes ∧
    s.paid ∈ f.entries ∧ Receives f b s.paid ∧
    g.impact.loss.atTime.through s.paid.time=true ∧ Receives g c s.redirect

theorem verified_iff (f g b c s) : verified f g b c s=true ↔ Assignment f g b c s := by
  simp only [verified,Assignment,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    accepted_iff,and_assoc]

def Parts (f g : File) (b c : Bond) (s : Sheet) (l r : Nat) :=
  Assignment f g b c s ∧ l+r=s.paid.what.units

def read (v : Reading) (f g : File) (s : Sheet) (l r : Nat) : Option (Account × Account) := do
  let (b,i) ← accounts v f
  let (c,j) ← accounts v g
  if joint f g b c && verified f g b c s && decide (l+r=s.paid.what.units)
  then some (settle b.units (i-r),settle c.units (j+r)) else none

def Allowed (v f g b c s l r a d) :=
  Accounted v f b ∧ Accounted v g c ∧ Together f g b c ∧
  Parts f g b c s l r ∧
  Balances b.units (volumeOf f b-r) a ∧ Balances c.units (volumeOf g c+r) d

theorem read_iff (v f g s l r a d) :
    read v f g s l r = some (a,d) ↔ ∃ b c, Allowed v f g b c s l r a d := by
  have pairs (P : Bond × Nat → Prop) : (∃ q, P q) ↔ ∃ b n, P (b,n) :=
    ⟨fun ⟨⟨b,n⟩,k⟩ => ⟨b,n,k⟩, fun ⟨b,n,k⟩ => ⟨(b,n),k⟩⟩
  simp only [read,bind,Option.bind_eq_some,Defects.if_result,Option.some.injEq,
    Prod.mk.injEq,pairs,accounts_iff,Bool.and_eq_true,joint_iff,verified_iff,
    decide_eq_true_eq,settle_iff,Allowed,Parts]
  constructor
  · rintro ⟨b,_,⟨p,rfl⟩,c,_,⟨q,rfl⟩,⟨⟨w,z⟩,e⟩,u,t⟩
    exact ⟨b,c,p,q,w,⟨z,e⟩,u,t⟩
  rintro ⟨b,c,p,q,w,⟨z,e⟩,u,t⟩
  exact ⟨b,_,⟨p,rfl⟩,c,_,⟨q,rfl⟩,⟨⟨w,z⟩,e⟩,u,t⟩

theorem paidAtLeast (p : Wire → Bool) (es e) (mem : e ∈ es) (yes : p e=true) :
    e.what.units ≤ amount p es := by
  induction es with
  | nil => cases mem
  | cons x xs ih =>
    rw [add_one]
    rcases List.mem_cons.mp mem with h|h
    · subst x; rw [if_pos yes]; exact Nat.le_add_right ..
    exact Nat.le_trans (ih h) (Nat.le_add_left ..)

theorem certified {v f g s l r b c a d} (w : Allowed v f g b c s l r a d) :
    l+r=s.paid.what.units ∧ l+r ≤ volumeOf f b ∧
    s.paid ∈ g.entries ∧
    (∀ e ∈ f.entries, e.uid=s.paid.uid → e=s.paid) ∧
    ¬Receives g c s.paid ∧ ¬Elsewhere f b s.paid ∧ ¬Elsewhere g c s.paid := by
  obtain ⟨p,_,⟨_,_,_,e,_,_,_,_,_,u⟩,⟨⟨_,_,_,i,h,_⟩,n⟩,_⟩ := w
  have q := (accepted_iff ..).mpr h
  refine ⟨n,n ▸ paidAtLeast _ _ _ i q,e ▸ i,fun x j k => (once p).2 x j s.paid i k,?_⟩
  rcases u _ i with ⟨_,a,b⟩|⟨a,_⟩|⟨a,_⟩
  · exact ⟨a,fun x => b (.inl x),fun x => b (.inr x)⟩
  · exact False.elim (a h)
  · exact False.elim (a h)

end Dogma.Injury.Restitution.Batch.Shares
