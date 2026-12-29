import Dogma.EstateDuty
import Dogma.PromiseChoice




set_option autoImplicit false
namespace Dogma.Personal.Transfer.Inheritance.OwnDuty
open Promise Routes Routes.Choice Secondary Secondary.Means
variable (b : Collateral.Case) (a : FileData) (t : Moment)

def cover : Cover :=
  ⟨b.payment.i,a.words,a.catalogue,a.deals,a.signed,b.payment.alreadySpent⟩



def packet : Packet :=
  let d := b.payment.primary.b
  ⟨⟨⟨d,a.born,a.defaultAt⟩,d,a.currency,d.units,.principal⟩,a.defaultAt.getD t,t,none,none⟩

def separate := b.payment.i.id != b.payment.primary.b.key

def suit := if separate b then own b a t else none

theorem suit_iff (r) :
    suit b a t=some r ↔ b.payment.i.id≠b.payment.primary.b.key ∧
    Conditions b a t ∧ 0<cap b ∧
    r=⟨b.payment.i.creditor,b.payment.i.surety,b.payment.i.id,
       b.payment.primary.b.key,.money a.currency,cap b⟩ := by
  by_cases k : b.payment.i.id=b.payment.primary.b.key <;> simp [suit,separate,k,own_iff]

abbrev Rows := List (Source × Option Nat)
inductive Error where
  | duplicate | conflict | unavailable | mismatch
  deriving Repr, DecidableEq

def same (row : Source × Option Nat) :=
  row.1 != .regular || row.2 == (suit b a t).map Suit.qty

def Agrees (xs : Rows) :=
  ∀ n, (Source.regular,n) ∈ xs → n=(suit b a t).map Suit.qty

theorem same_iff (xs : Rows) :
    xs.all (same b a t)=true ↔ Agrees b a t xs := by
  rw [List.all_eq_true]
  constructor
  · intro h n g
    simpa [same] using h (.regular,n) g
  · intro h row j
    obtain ⟨s,n⟩ := row
    by_cases e : s=.regular
    · subst s
      simp [same,h n j]
    · simp [same,e]

variable (v : Reading) (e : Evidence)
def base := written (cover b a) (packet b a t) v e

def inspect : Except Error Rows :=
  if separate b then
    if e = .conflict then .error .conflict
    else match base b a t v e with
    | none => .error .unavailable
    | some xs => if xs.all (same b a t) then .ok xs else .error .mismatch
  else .error .duplicate

def Consistent (xs : Rows) :=
  b.payment.i.id≠b.payment.primary.b.key ∧ e≠.conflict ∧ base b a t v e=some xs ∧
    Agrees b a t xs

theorem inspect_iff (xs) :
    inspect b a t v e=.ok xs ↔ Consistent b a t v e xs := by
  by_cases k : b.payment.i.id=b.payment.primary.b.key
  · simp [inspect,separate,Consistent,k]
  by_cases u : e=.conflict
  · simp [inspect,separate,Consistent,u,k]
  cases c : base b a t v e with
  | none => simp [inspect,separate,Consistent,k,u,c]
  | some ys =>
    cases d : ys.all (same b a t) <;> simp [inspect,separate,Consistent,k,u,c,d] <;>
      intro eq <;> subst xs <;> simp [←same_iff,d]

theorem duplicate :
    inspect b a t v e=.error .duplicate ↔ b.payment.i.id=b.payment.primary.b.key := by
  unfold inspect
  split
  · next g =>
    have k : b.payment.i.id≠b.payment.primary.b.key := (bne_iff_ne ..).mp g
    simp only [k]
    split
    · simp
    · cases base b a t v e <;> simp <;> split <;> simp
  · next g => simp [separate] at g; simp [g]

theorem untouched (m p) :
    inspect {b with payment:={b.payment with move:=m,paid:=p}} a t v e=
      inspect b a t v e := rfl

end Dogma.Personal.Transfer.Inheritance.OwnDuty
