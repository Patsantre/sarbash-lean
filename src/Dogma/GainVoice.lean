import Dogma.Gain
set_option autoImplicit false
namespace Dogma.Gain.Author



inductive Example where
  | paymentWithoutDebt
  | mixture (kind : Material)
  | wrongToOwner
  | invalidTransfer
  deriving Repr, DecidableEq

def basis : Example → Ground
  | .wrongToOwner => .injury
  | .invalidTransfer => .restitution
  | .paymentWithoutDebt | .mixture _ => .enrichment

theorem cases_iff (e) : basis e=.enrichment ↔
    e=.paymentWithoutDebt ∨ e=.mixture .animals ∨ e=.mixture .timber := by
  cases e with
  | mixture k => cases k <;> simp [basis]
  | _ => simp [basis]

theorem excess (e b) (h : recover e=some b) :
    b.basis=basis .paymentWithoutDebt ∧ b.debtor=e.what.recipient ∧
    b.creditor=e.what.sender ∧ e.what.supported+b.units=e.what.delivered := by
  obtain ⟨_,_,n,_,eq,rfl⟩ := (recover_iff ..).mp h
  exact ⟨rfl,rfl,rfl,eq⟩



inductive Side where | left | right
  deriving DecidableEq, Repr
def consistent (k : Material) (a b : Holdings) (s : Side) (n : Nat) : Prop :=
  basis (.mixture k)=.enrichment ∧ Conserves a b ∧ 0<n ∧
    shifts a b=(match s with | .left => (n,0) | .right => (0,n))

theorem movement (k a b s n) : consistent k a b s n ↔ 0<n ∧
    (s=.left ∧ b.left=a.left+n ∧ a.right=b.right+n ∨
     s=.right ∧ b.right=a.right+n ∧ a.left=b.left+n) := by
  cases s <;> simp [consistent,shifts,Conserves,basis] <;> omega

theorem unnamed (k : Material) (m n : Nat) (pos : 0<n) (bound : n≤m) :
    consistent k ⟨m,m⟩ ⟨m+n,m-n⟩ .left n ∧
    consistent k ⟨m,m⟩ ⟨m-n,m+n⟩ .right n := by
  rw [movement,movement]
  simp [pos,Nat.sub_add_cancel bound]

theorem twoSizes (k : Material) :
    consistent k ⟨2,2⟩ ⟨3,1⟩ .left 1 ∧
    consistent k ⟨2,2⟩ ⟨4,0⟩ .left 2 ∧
    consistent k ⟨1,1⟩ ⟨2,0⟩ .left 1 ∧
    consistent k ⟨1,1⟩ ⟨0,2⟩ .right 1 ∧
    basis (.mixture k)=.enrichment ∧ shifts ⟨1,1⟩ ⟨1,1⟩=(0,0) := by
  exact ⟨(unnamed k 2 1 (by decide) (by decide)).1,(unnamed k 2 2 (by decide) (by decide)).1,
    (unnamed k 1 1 (by decide) (by decide)).1,(unnamed k 1 1 (by decide) (by decide)).2,rfl,rfl⟩
end Dogma.Gain.Author
