import Dogma.GuaranteeTailPayment
set_option autoImplicit false
namespace Dogma.Guarantee.Settlement.Tail
open Obligations.IndependentGuarantee

def quote (a : Samples.Answer) :=
  match a with
  | .unique n => Intake.Result.nominal n
  | _ => .unresolved

theorem amount_iff (f d q ks m n) :
    quote (compute f d q ks m)=.nominal n ↔ range f d q ks m ∧ Determined f d q n := by
  rw [←computes]
  cases compute f d q ks m <;> simp [quote]

def terms (c : Case Key Person) (t : Terms Key Person) (d : Moment) (ks : List Key) (m : Nat) :=
  match c.windowAt t (.atMoment ⟨d.day,d.pos⟩) with
  | .error _ => Intake.Result.missingHistory
  | .ok none => .outside
  | .ok (some w) =>
    if Intake.within d w && decide (t.issued≤d.day) then
      quote (compute c.observed d.day t.quantity ks m)
    else .outside

def document (doc : Document Key Person) (c : Case Key Person) (d : Moment)
    (ks : List Key) (m : Nat) :=
  match doc.review with
  | .error _ => Intake.Result.badDocument
  | .ok (.independent t) => terms c t d ks m
  | _ => .otherRegime

theorem terms_iff (c t d ks m n) : terms c t d ks m=.nominal n ↔
    ∃ w, c.windowAt t (.atMoment ⟨d.day,d.pos⟩)=.ok (some w) ∧
      w.first≤d.day ∧ d.day≤w.last ∧ t.issued≤d.day ∧
      range c.observed d.day t.quantity ks m ∧ Determined c.observed d.day t.quantity n := by
  cases h : c.windowAt t (.atMoment ⟨d.day,d.pos⟩) with
  | error _ => simp [terms,h]
  | ok w =>
    cases w with
    | none => simp [terms,h]
    | some w =>
      simp only [terms,h]
      split
      · rename_i ok
        simp only [Bool.and_eq_true,Intake.within,decide_eq_true_eq] at ok
        simp [amount_iff,ok.1.1,ok.1.2,ok.2]
      · rename_i no
        simp only [Bool.and_eq_true,Intake.within,decide_eq_true_eq] at no
        simp
        exact fun a b i _ _ => no ⟨⟨a,b⟩,i⟩

theorem documented (doc c d ks m n) : document doc c d ks m=.nominal n ↔
    ∃ t, doc.review=.ok (.independent t) ∧
      ∃ w, c.windowAt t (.atMoment ⟨d.day,d.pos⟩)=.ok (some w) ∧
        w.first≤d.day ∧ d.day≤w.last ∧ t.issued≤d.day ∧
        range c.observed d.day t.quantity ks m ∧ Determined c.observed d.day t.quantity n := by
  cases h : doc.review with
  | error _ => simp [document,h]
  | ok p => cases p <;> simp [document,h,terms_iff]

theorem unchanged (doc c d ks m) (h : Intake.inspect doc c d≠.unresolved) :
    document doc c d ks m=Intake.inspect doc c d := by
  cases p : doc.review with
  | error _ => simp [document,Intake.inspect,p]
  | ok t =>
    cases t <;> simp only [document,Intake.inspect,p] at h ⊢ <;> try rfl
    unfold terms Intake.readTerms at *
    split <;> simp_all
    split <;> simp_all
    split at h <;> simp_all [compute,quote]

end Dogma.Guarantee.Settlement.Tail
