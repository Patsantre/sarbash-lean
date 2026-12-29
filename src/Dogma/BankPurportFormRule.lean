import Dogma.BankPurportForm


set_option autoImplicit false

namespace Dogma.Guarantee.BankPurport.Form
open Obligations.IndependentGuarantee Issuance



def proposal (x : Facts) (c : Conclusion) : Option Bool :=
  if seen x .independentOnly then none
  else match c with
    | .presumed | .confirmed => some true
    | .rebutted => some false
    | _ => none



def qualify (m : Medium) (r : Reading) (x : Facts) : Option Bool :=
  (proposal x (infer m r x)).bind fun p =>
    applyRule x.paper.text (x.free == .yes) p x.creditor

theorem paper_qualify (r : Reading) (x : Facts) :
    qualify .paper r x = BankPurport.qualify r x := by
  rw [qualify, paper_infer]
  have eq : proposal x (BankPurport.infer r x) = forRule r x := by
    unfold proposal forRule
    cases BankPurport.infer r x <;> rfl
  rw [eq]
  rfl



theorem by_interest (m : Medium) (r : Reading) (x : Facts) :
    qualify m r x = (proposal x (infer m r x)).bind
      (fun p => (interest x.creditor).map fun i => p && i) := by
  unfold qualify
  cases e : proposal x (infer m r x) with
  | none => rfl
  | some p =>
    have hs : InScope m x := by
      apply (scope_iff ..).mp
      cases g : (issued m x && x.free == .yes) with
      | true => rfl
      | false => simp [infer, g, proposal] at e
    obtain ⟨⟨_,kind,terms⟩,free⟩ := hs
    have ok := (complete_iff _).mpr terms
    have route := (issuer_iff _).2.2.mpr kind
    have compatible (k : Bool) :
        reconstructed .inferred x.paper.text ⟨true,p,k,false⟩ = (p && k) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [Bool.and_eq_true, true_and, if_true] using
        transfer .inferred x.paper.text ⟨true,p,k,false⟩ ok kind
    change applyRule _ _ _ _ = (interest x.creditor).map _
    simp only [applyRule, route, ok, free, beq_self_eq_true, Bool.and_self, if_true, compatible]

def Basis (m : Medium) (r : Reading) (x : Facts) : Prop :=
  InScope m x ∧ ¬ Seen x .independentOnly ∧ ¬ Rebuts x ∧
    (Seen x .undertake ∨ r = .presume)

def Refuted (m : Medium) (x : Facts) : Prop := InScope m x ∧ ¬ Supports x ∧ Rebuts x

def Justified (m : Medium) (r : Reading) (x : Facts) : Prop := Basis m r x ∧ Favorable x

theorem proposal_iff (m : Medium) (r : Reading) (x : Facts) :
    (proposal x (infer m r x) = some true ↔ Basis m r x) ∧
    (proposal x (infer m r x) = some false ↔ Refuted m x) := by
  simp only [proposal, infer, Basis, Refuted, ← scope_iff, Supports, Rebuts, ← seen_iff, ← Bool.or_eq_true]
  cases (issued m x && x.free == .yes) <;> cases seen x .independentOnly <;>
    cases seen x .undertake <;> cases (seen x .noIntent || seen x .informationOnly) <;>
    cases r <;> decide

theorem qualify_iff (m : Medium) (r : Reading) (x : Facts) :
    (qualify m r x = some true ↔ Justified m r x) ∧
    (qualify m r x = some false ↔
      (Basis m r x ∧ x.creditor = .no) ∨ (Refuted m x ∧ x.creditor ≠ .conflict)) ∧
    (qualify m r x = none ↔ (¬ Basis m r x ∧ ¬ Refuted m x) ∨ x.creditor = .conflict) := by
  obtain ⟨yes,no⟩ := proposal_iff m r x
  simp only [by_interest, Justified, Favorable, ← yes, ← no]
  cases proposal x (infer m r x) with
  | none => cases x.creditor <;> decide
  | some p => cases p <;> cases x.creditor <;> decide

theorem silent_iff (m : Medium) (r : Reading) (x : Facts)
    (s : ¬ Supports x) (n : ¬ Rebuts x) :
    qualify m r x = some true ↔ InScope m x ∧ r = .presume ∧
      (x.creditor = .yes ∨ x.creditor = .unknown) := by
  have u : ¬ Seen x .undertake := fun h => s (.inl h)
  have i : ¬ Seen x .independentOnly := fun h => s (.inr h)
  simp [(qualify_iff m r x).1, Justified, Basis, n, u, i, Favorable, and_assoc]

theorem separate_pact {m : Medium} {r : Reading} {x : Facts}
    (h : qualify m r x = some true) (signed : Bool) :
    reconstructed .separate x.paper.text ⟨true,true,true,signed⟩ = true ↔ signed = true := by
  obtain ⟨_,k,t⟩ := ((qualify_iff ..).1.mp h).1.1.1
  simpa using
    transfer .separate _ ⟨true,true,true,signed⟩ ((complete_iff _).mpr t) k

end Dogma.Guarantee.BankPurport.Form
