import Dogma.Repeat




set_option autoImplicit false
namespace Dogma.Repeat

inductive Route where | creditor | debtor
  deriving Repr, DecidableEq

def Rights.enables (p : Rights) : Route → Bool
  | .creditor => p.refund
  | .debtor => p.regress



inductive Election where | consideration | demand | firstPayment
  deriving Repr, DecidableEq

def locked (e : Election) (demand paid : Option Route) : Option Route :=
  match e with
  | .demand => demand <|> paid
  | .consideration | .firstPayment => paid




def collectible (p : Rights) (n k d : Nat) (q : Route) : Nat :=
  if p.enables q then min n (match q with | .creditor => k | .debtor => d) else 0

theorem choice_value (n k d : Nat) :
    let p : Rights := ⟨true,true⟩
    max (collectible p n k d .creditor) (collectible p n k d .debtor) =
      min n (max k d) := by
  change max (min n k) (min n d) = min n (max k d)
  omega

theorem practical_difference (n : Nat) (pos : 0 < n) :
    let p : Rights := ⟨true,true⟩
    collectible p n 0 n .creditor < collectible p n 0 n .debtor ∧
    collectible p n n 0 .debtor < collectible p n n 0 .creditor := by
  change min n 0 < min n n ∧ min n 0 < min n n
  omega




structure Receipts where
  fromCreditor : Nat
  fromDebtor : Nat
  deriving Repr, DecidableEq

def admissible (n : Nat) (p : Rights) (pick : Option Route) (s : Receipts) : Bool :=
  decide (s.fromCreditor + s.fromDebtor ≤ n) &&
  (s.fromCreditor == 0 || (p.refund && pick != some .debtor && s.fromDebtor == 0)) &&
  (s.fromDebtor == 0 || (p.regress && pick != some .creditor && s.fromCreditor == 0))



def Realizable (n : Nat) (p : Rights) (pick : Option Route) (s : Receipts) : Prop :=
    s = ⟨0,0⟩ ∨
    (p.refund = true ∧ (pick = none ∨ pick = some .creditor) ∧
      ∃ m, 0 < m ∧ m ≤ n ∧ s = ⟨m,0⟩) ∨
    (p.regress = true ∧ (pick = none ∨ pick = some .debtor) ∧
      ∃ m, 0 < m ∧ m ≤ n ∧ s = ⟨0,m⟩)

theorem collection_iff (n : Nat) (p : Rights) (pick : Option Route) (s : Receipts) :
    admissible n p pick s = true ↔ Realizable n p pick s := by
  obtain ⟨x,y⟩ := s
  have co (a : Bool) (b : Option Route) :
      (a = true ∧ b ≠ some .debtor) ↔ (a = true ∧ (b = none ∨ b = some .creditor)) := by
    cases b with
    | none => simp
    | some q => cases q <;> simp
  have de (a : Bool) (b : Option Route) :
      (a = true ∧ b ≠ some .creditor) ↔ (a = true ∧ (b = none ∨ b = some .debtor)) := by
    cases b with
    | none => simp
    | some q => cases q <;> simp
  cases x <;> cases y <;>
    simp [admissible, Realizable, co, de, and_assoc, and_left_comm, and_comm] <;>
    first | exact co _ _ | exact de _ _ | skip

theorem only_once {n : Nat} {p : Rights} {pick : Option Route} {s : Receipts}
    (ok : admissible n p pick s = true) :
    s.fromCreditor + s.fromDebtor ≤ n ∧
    (s.fromCreditor = 0 ∨ s.fromDebtor = 0) := by
  rcases (collection_iff n p pick s).mp ok with h | ⟨_,_,m,_,le,h⟩ | ⟨_,_,m,_,le,h⟩ <;>
    subst s <;> simp_all



theorem cross_check (n : Nat) (pos : n > 0) :
    let p : Rights := ⟨true,true⟩
    admissible n p none ⟨n,0⟩ = true ∧
    admissible n p none ⟨0,n⟩ = true ∧
    admissible n p none ⟨n,n⟩ = false := by
  simp [admissible, Nat.ne_of_gt pos]


theorem split_boundary :
    (1:Nat) + 1 ≤ 2 ∧ admissible 2 ⟨true,true⟩ none ⟨1,1⟩ = false := by decide




structure Outstanding where
  own : Nat
  derivative : Nat
  deriving Repr, DecidableEq

def after (x n r b : Nat) : Outstanding := ⟨x-r,n-b⟩

theorem remaining_iff (x n r b : Nat) (u : Outstanding) (hr : r ≤ x) (hb : b ≤ n) :
    after x n r b = u ↔ u.own + r = x ∧ u.derivative + b = n := by
  obtain ⟨a,c⟩ := u
  simp only [after,Outstanding.mk.injEq]
  omega



theorem equilibrium (principal x n r b : Nat) (hr : r ≤ x) (hb : b ≤ n) :
    (principal + x + n - (r + b) = principal) ↔ r = x ∧ b = n := by
  omega

theorem cannot_forget_ground :
    ¬ ∃ read : Nat → Nat → Nat → Outstanding,
      ∀ x n r b : Nat, r ≤ x → b ≤ n → read x n (r+b) = after x n r b := by
  rintro ⟨decode,ok⟩
  have a := ok 1 1 1 0 (by decide) (by decide)
  have b := ok 1 1 0 1 (by decide) (by decide)
  have bad : after 1 1 1 0 = after 1 1 0 1 := a.symm.trans b
  exact (by decide : after 1 1 1 0 ≠ after 1 1 0 1) bad

end Dogma.Repeat
