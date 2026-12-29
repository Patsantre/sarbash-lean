import Dogma.PromiseAgreed





set_option autoImplicit false
namespace Dogma.PactMotive
open Personal Personal.Promise Personal.Promise.Triangle
open Backing.Schedule (Plan)


inductive Charge where
  | ordinary
  | stipulated (payer recipient : Person) (sum : Nat)
  deriving Repr, DecidableEq



def withFee (w : Writing) (n : Nat) : Writing :=
  {w with
    beneficiary := {w.beneficiary with terms := {w.beneficiary.terms with consideration := n}}
    giver := {w.giver with terms := {w.giver.terms with consideration := n}}}



def check (w : Writing) (p : Plan) (t : Moment) : Bool :=
  basis w == w.giver.terms && Agreed.accepts (withFee w 0) p t


def charge (w : Writing) : Charge :=
  match (basis w).consideration with
  | 0 => .ordinary
  | n+1 => .stipulated w.beneficiary.who w.giver.who (n+1)



def confirm (w : Writing) (p : Plan) (t : Moment) : Option Charge :=
  if check w p t then some (charge w) else none


def Signed (w : Writing) (p : Plan) (t : Moment) : Prop :=
  let b := basis w
  b = w.giver.terms ∧
  b.principal = p.price ∧ b.goods = p.goods ∧ b.first = p.first ∧
  b.installment = p.part ∧ b.last = p.last ∧
  w.beneficiary.who = p.price.creditor ∧ w.giver.who = b.third ∧
  p.price.debtor ≠ b.third ∧ p.price.creditor ≠ b.third ∧
  p.price.creditor ≠ p.price.debtor ∧ b.formation = p.contract.concluded ∧
  w.beneficiary.date.through t = true ∧ w.giver.date.through t = true ∧
  b.deed ≠ p.price.key ∧ b.deed ≠ p.goods.key ∧ b.limit.getD 1 ≠ 0

def Written (w : Writing) (p : Plan) : Charge → Prop
  | .ordinary => (basis w).consideration = 0 ∧ w.giver.terms.consideration = 0
  | .stipulated k s n => k = p.price.creditor ∧ s = (basis w).third ∧
      0 < n ∧ (basis w).consideration = n ∧ w.giver.terms.consideration = n

theorem check_iff (w p t) : check w p t = true ↔ Signed w p t := by
  simp only [check, Signed, Bool.and_eq_true, beq_iff_eq]
  apply and_congr_right
  intro same
  simp only [basis] at same
  simp only [Agreed.accepts, matchesPrice, withFee, basis, date, through,
    distinct, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, same, true_and, and_assoc, and_true]

theorem charge_iff (w p t) (h : Signed w p t) (c) :
    charge w = c ↔ Written w p c := by
  obtain ⟨same,_,_,_,_,_,k,s,_⟩ := h
  cases c <;> cases e : (basis w).consideration <;>
    simp [charge, Written, e, k, s, ← same, eq_comm] <;> omega

theorem confirm_iff (w p t c) :
    confirm w p t = some c ↔ Signed w p t ∧ Written w p c := by
  unfold confirm
  split
  · rename_i h
    rw [check_iff] at h
    simp only [Option.some.injEq, h, true_and, charge_iff w p t h]
  · rename_i h
    rw [check_iff] at h
    simp [h]

theorem unconfirmed_iff (w p t) :
    confirm w p t = none ↔ ¬ Signed w p t := by
  simp [confirm, check_iff]


theorem oldCheck_iff (w p t) :
    Agreed.accepts w p t = true ↔ confirm w p t = some .ordinary := by
  rw [confirm_iff]
  by_cases same : basis w = w.giver.terms
  · by_cases n : (basis w).consideration = 0 <;>
      simp [Agreed.accepts, Signed, Written, matchesPrice, distinct, date,
        through, ← same, n, and_assoc]
  · simp [Agreed.accepts, Signed, same]


theorem sameSignatures (w p t n) (h : basis w = w.giver.terms) :
    Signed (withFee w n) p t ↔ Signed w p t := by
  simp only [basis] at h
  simp [Signed, withFee, basis, h]

theorem mismatch (w p t) (h : (basis w).consideration ≠ w.giver.terms.consideration) :
    confirm w p t = none := by
  apply (unconfirmed_iff ..).mpr
  exact fun s => h (congrArg Clause.consideration s.1)

end Dogma.PactMotive
