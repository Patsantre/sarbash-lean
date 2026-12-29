import Dogma.CurrencyCases




set_option autoImplicit false
namespace Dogma.Currency

inductive Gap where | partialClause | incompatible | unpublished | invalidRate | precision
  deriving Repr, DecidableEq

def reason (i : Interpretation) (u : Unit) (paid n : Nat) (l a : Clause) (t : Table) : Option Gap :=
  match fixing i u paid l a with
  | none => some (if allowed i l a then .incompatible else .partialClause)
  | some k =>
    match t k with
    | none => some .unpublished
    | some s =>
      if s.numerator == 0 || s.denominator == 0 then some .invalidRate
      else if (n*s.numerator)%s.denominator != 0 then some .precision
      else none

theorem resolved_iff (i : Interpretation) (u : Unit) (paid n : Nat) (l a : Clause) (t : Table) :
    reason i u paid n l a t = none ↔ ∃ k s x, Exchange i u paid n l a t k s x := by
  simp only [reason,Exchange,← fixing_iff,← Scale.exact_iff]
  cases fixing i u paid l a with
  | none => simp
  | some k =>
    cases e : t k with
    | none => simp [e]
    | some s =>
      simp [e,Scale.exact,Nat.pos_iff_ne_zero]
      split <;> simp_all
      all_goals try omega
      all_goals split <;> simp_all

theorem why :
    reason .pair x 9 10 {} {day:=some 8} price = some .partialClause ∧
    reason .fields x 9 10 {day:=some 9} {day:=some 8} price = some .incompatible ∧
    reason .fields (.account 0) 9 10 {} {} price = some .unpublished ∧
    reason .fields x 9 10 {} {} (fun _ => some ⟨0,1⟩) = some .invalidRate ∧
    reason .fields x 9 11 {} {} (fun _ => some ⟨3,2⟩) = some .precision ∧
    reason .fields x 9 10 {} {} (fun _ => some ⟨3,2⟩) = none := by decide

end Dogma.Currency
