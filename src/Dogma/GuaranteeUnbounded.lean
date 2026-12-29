import Dogma.GuaranteeRamp
set_option autoImplicit false
namespace Dogma.Guarantee.Settlement.Tail

def trial (f : Feed) (d : Nat) (q : Price) (x : Nat) :=
  amount (fill f (fun _ => x) d) d q

def ramp (f : Feed) (d : Nat) : Price → Ramp
  | .fixed _ => ⟨0,0⟩
  | .observed i => if (f i d).isSome then ⟨0,0⟩ else ⟨0,1⟩
  | .add u v => join (ramp f d u) (ramp f d v)
  | .subtract u v => lower (ramp f d u) (ramp f d v) (trial f d u) (trial f d v)
  | .atMost k u => cap (ramp f d u) k
  | .fromDay t u v => if d<t then ramp f d u else ramp f d v

theorem stable (f d q) : Stable (trial f d q) (ramp f d q) := by
  induction q with
  | fixed n => intro _ _; rfl
  | observed i =>
    intro n _
    cases t : f i d <;> simp [ramp,trial,amount,fill,t]
  | add u v i j => exact plus i j
  | subtract u v i j => exact minus i j
  | atMost k u i => exact bounded i k
  | fromDay t u v i j =>
    by_cases a : d<t
    · simp only [ramp,if_pos a]
      have e : trial f d (.fromDay t u v)=trial f d u := by
        funext x
        simp [trial,amount,a]
      rw [e]
      exact i
    · simp only [ramp,if_neg a]
      have e : trial f d (.fromDay t u v)=trial f d v := by
        funext x
        simp [trial,amount,a]
      rw [e]
      exact j

def accepts (f : Feed) (d : Nat) (k : Key) : Price → Bool
  | .fixed _ => true
  | .observed i => (f i d).isSome || i==k
  | .add u v | .subtract u v => accepts f d k u && accepts f d k v
  | .atMost _ u => accepts f d k u
  | .fromDay t u v => if d<t then accepts f d k u else accepts f d k v

def Cites (d : Nat) (i : Key) : Price → Prop
  | .fixed _ => False
  | .observed j => i=j
  | .add u v | .subtract u v => Cites d i u ∨ Cites d i v
  | .atMost _ u => Cites d i u
  | .fromDay t u v => (d<t ∧ Cites d i u) ∨ (t≤d ∧ Cites d i v)

def One (f : Feed) (d : Nat) (k : Key) (q : Price) :=
  ∀ j, Cites d j q → f j d=none → j=k

theorem domain (f d k q) : accepts f d k q=true ↔ One f d k q := by
  induction q with
  | fixed _ => simp [accepts,One,Cites]
  | observed i =>
      simp only [accepts,One,Cites,Bool.or_eq_true,beq_iff_eq,forall_eq]
      cases f i d <;> simp
  | add u v i j | subtract u v i j =>
      simp only [accepts,Bool.and_eq_true,i,j,One,Cites]
      exact ⟨fun ⟨p,r⟩ l h => h.elim (p l) (r l),fun p =>
        ⟨fun l h => p l (.inl h), fun l h => p l (.inr h)⟩⟩
  | atMost _ _ i => exact i
  | fromDay t u v i j =>
      by_cases z : d<t
      · simp [accepts,z,i,One,Cites,Nat.not_le_of_gt z]
      · simp [accepts,z,j,One,Cites,Nat.le_of_not_lt z]

theorem key (f d k q) (u : Input) (h : accepts f d k q=true) :
    amount (fill f u d) d q=trial f d q (u k) := by
  unfold trial
  induction q with
  | fixed n => rfl
  | observed i =>
    cases s : f i d with
    | none =>
      have e : i=k := (domain ..).mp h i rfl s
      rw [e]
      simp [amount,fill,←e,s]
    | some n => simp [amount,fill,s]
  | add x y a b | subtract x y a b =>
    simp only [accepts,Bool.and_eq_true] at h
    simp only [amount,a h.1,b h.2]
  | atMost n x a => simp only [amount,a h]
  | fromDay t x y a b =>
    by_cases z : d<t
    · simp only [accepts,if_pos z] at h
      simp only [amount,if_pos z,a h]
    · simp only [accepts,if_neg z] at h
      simp only [amount,if_neg z,b h]

end Dogma.Guarantee.Settlement.Tail
