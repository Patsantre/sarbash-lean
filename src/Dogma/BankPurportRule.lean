import Dogma.BankPurport



set_option autoImplicit false

namespace Dogma.Guarantee.BankPurport
open Issuance Issuance.Sole




def forRule (r : Reading) (x : Facts) : Option Bool :=
  if seen x .independentOnly then none
  else match infer r x with
    | .confirmed | .presumed => some true
    | .rebutted => some false
    | _ => none

def Basis (r : Reading) (x : Facts) : Prop :=
  InScope x ∧ ¬ Seen x .independentOnly ∧ ¬ Rebuts x ∧
    (Supports x ∨ r = .presume)

def Refuted (x : Facts) : Prop :=
  InScope x ∧ ¬ Supports x ∧ Rebuts x

theorem forRule_iff (r : Reading) (x : Facts) (p : Bool) :
    forRule r x = some p ↔ if p then Basis r x else Refuted x := by
  have yes : forRule r x = some true ↔ ¬ Seen x .independentOnly ∧
      (infer r x = .confirmed ∨ infer r x = .presumed) := by
    rw [← seen_iff, forRule]
    cases seen x .independentOnly <;> cases infer r x <;> decide
  have no : forRule r x = some false ↔ ¬ Seen x .independentOnly ∧
      infer r x = .rebutted := by
    rw [← seen_iff, forRule]
    cases seen x .independentOnly <;> cases infer r x <;> decide
  cases p
  · rw [no, infer_iff]
    change (¬ Seen x .independentOnly ∧ Refuted x) ↔ Refuted x
    exact ⟨And.right, fun a => ⟨fun h => a.2.1 (.inr h), a⟩⟩
  · rw [yes, infer_iff, infer_iff]
    constructor
    · rintro ⟨e, ⟨a,b,c⟩ | ⟨a,_,c,d⟩⟩
      · exact ⟨a,e,c,.inl b⟩
      · exact ⟨a,e,c,.inr d⟩
    · intro h
      change Basis r x at h
      obtain ⟨a,e,c,d⟩ := h
      refine ⟨e,?_⟩
      by_cases b : Supports x
      · exact .inl ⟨a,b,c⟩
      · exact .inr ⟨a,b,c,d.resolve_left b⟩

theorem prior_scope {r : Reading} {x : Facts} {p : Bool}
    (h : forRule r x = some p) : InScope x := by
  have a := (forRule_iff ..).mp h
  cases p <;> exact a.1



theorem old_rule (x : Facts) (h : InScope x) (p : Bool) :
    applyRule x.paper.text (x.free == .yes) p x.creditor =
      (Issuance.interest x.creditor).map (fun k => p && k) := by
  obtain ⟨_,kind,terms,will⟩ := h
  have a := (complete_iff _).mpr terms
  have b := (issuer_iff _).2.2.mpr kind
  have test (k : Bool) :
      reconstructed .inferred x.paper.text ⟨true,p,k,false⟩ = (p && k) := by
    have eqv := transfer .inferred x.paper.text ⟨true,p,k,false⟩ a kind
    cases p <;> cases k <;>
      cases e : reconstructed .inferred x.paper.text _ <;> simp_all
  simp only [applyRule, b, a, will, beq_self_eq_true, Bool.and_self, if_true]
  cases Issuance.interest x.creditor with
  | none => rfl
  | some k => exact congrArg some (test k)


def qualify (r : Reading) (x : Facts) : Option Bool := do
  let p ← forRule r x
  applyRule x.paper.text (x.free == .yes) p x.creditor

def Favorable (x : Facts) : Prop := x.creditor = .yes ∨ x.creditor = .unknown
def Justified (r : Reading) (x : Facts) : Prop := Basis r x ∧ Favorable x

theorem qualify_iff (r : Reading) (x : Facts) (b : Bool) :
    qualify r x = some b ↔
      if b then Justified r x
      else (Basis r x ∧ x.creditor = .no) ∨ (Refuted x ∧ x.creditor ≠ .conflict) := by
  have pos : forRule r x = some true ↔ Basis r x := forRule_iff r x true
  have neg : forRule r x = some false ↔ Refuted x := forRule_iff r x false
  simp only [qualify, Justified, Favorable, ← pos, ← neg]
  cases f : forRule r x with
  | none => cases b <;> simp
  | some p =>
    change applyRule x.paper.text (x.free == .yes) p x.creditor = some b ↔ _
    rw [old_rule x (prior_scope f)]
    cases x.creditor <;> cases p <;> cases b <;> decide

theorem justified_iff (r : Reading) (x : Facts) :
    qualify r x = some true ↔ Justified r x := qualify_iff r x true

theorem undecided_iff (r : Reading) (x : Facts) :
    qualify r x = none ↔ (¬ Basis r x ∧ ¬ Refuted x) ∨ x.creditor = .conflict := by
  have pos : forRule r x = some true ↔ Basis r x := forRule_iff r x true
  have neg : forRule r x = some false ↔ Refuted x := forRule_iff r x false
  rw [← pos, ← neg, qualify]
  cases f : forRule r x with
  | none => simp
  | some p =>
    change applyRule x.paper.text (x.free == .yes) p x.creditor = none ↔ _
    rw [old_rule x (prior_scope f)]
    cases x.creditor <;> cases p <;> decide



theorem separate_pact (r : Reading) (x : Facts) (h : qualify r x = some true)
    (signed : Bool) :
    reconstructed .separate x.paper.text ⟨true,true,true,signed⟩ = true ↔ signed = true := by
  obtain ⟨⟨⟨_,k,t,_⟩,_⟩,_⟩ := (justified_iff ..).mp h
  exact (transfer .separate _ _ ((complete_iff _).mpr t) k).trans
    ⟨fun a => a.2.2, fun a => ⟨rfl,rfl,a⟩⟩

end Dogma.Guarantee.BankPurport
