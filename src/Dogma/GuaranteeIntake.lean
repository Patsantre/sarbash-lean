import Dogma.GuaranteeDispatch

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000
namespace Dogma.Guarantee.Intake
open Obligations.IndependentGuarantee
open Obligations.PerformanceTerm (Window)

inductive Result where
  | badDocument | otherRegime | missingHistory | outside | unresolved | nominal (amount : Nat)
  deriving DecidableEq, Repr

def within (d : Moment) (w : Window) := decide (w.first≤d.day ∧ d.day≤w.last)



def readTerms (c : Case Key Person) (t : Terms Key Person) (d : Moment) :=
  match c.windowAt t (.atMoment ⟨d.day,d.pos⟩) with
  | .error _ => Result.missingHistory
  | .ok none => Result.outside
  | .ok (some w) =>
    if within d w && decide (t.issued≤d.day) then
      match Settlement.resolve c.observed d.day t.quantity with
      | none => Result.unresolved
      | some n => Result.nominal n
    else .outside

def inspect (doc : Document Key Person) (c : Case Key Person) (d : Moment) :=
  match doc.review with
  | .error _ => Result.badDocument
  | .ok (.independent t) => readTerms c t d
  | _ => .otherRegime

theorem ordinary (c t d n) : readTerms c t d=.nominal n ↔
    ∃ w, c.windowAt t (.atMoment ⟨d.day,d.pos⟩)=.ok (some w) ∧
      w.first≤d.day ∧ d.day≤w.last ∧ t.issued≤d.day ∧
      Settlement.Calculates c.observed d.day t.quantity n := by
  cases h : c.windowAt t (.atMoment ⟨d.day,d.pos⟩) with
  | error _ => simp [readTerms,h]
  | ok v =>
    cases v with
    | none => simp [readTerms,h]
    | some w =>
      simp only [readTerms,h]
      split
      · rename_i ok
        simp only [Bool.and_eq_true,within,decide_eq_true_eq] at ok
        cases q : Settlement.resolve c.observed d.day t.quantity <;>
          simp [←Settlement.calculates,q,ok.1.1,ok.1.2,ok.2]
      · rename_i no
        simp only [Bool.and_eq_true,within,decide_eq_true_eq] at no
        simp
        exact fun a b i _ => no ⟨⟨a,b⟩,i⟩

theorem documented (doc c d n) : inspect doc c d=.nominal n ↔
    ∃ t, doc.review=.ok (.independent t) ∧
      ∃ w, c.windowAt t (.atMoment ⟨d.day,d.pos⟩)=.ok (some w) ∧
        w.first≤d.day ∧ d.day≤w.last ∧ t.issued≤d.day ∧
        Settlement.Calculates c.observed d.day t.quantity n := by
  cases a : doc.review with
  | error _ => simp [inspect,a]
  | ok p => cases p <;> simp [inspect,a,ordinary]

def proof (es : List (Commencement.Entry Key Person)) : Case Key Person :=
  {sentOn:=none,issueHistory:=some {entries:=es,completeThrough:=some (.endOfDay 24)}}
def sent := proof [Sent.send .dispatched 1]
def inFile := proof [Sent.send .prepared 1]
theorem review :
    report bankDoc=[1,0,400] ∧
    inspect bankDoc inFile ⟨3,1⟩=.outside ∧
    inspect bankDoc sent ⟨2,0⟩=.outside ∧
    inspect bankDoc sent ⟨2,1⟩=.nominal 400 ∧
    inspect bankDoc sent ⟨20,2⟩=.nominal 400 ∧
    inspect bankDoc sent ⟨21,1⟩=.outside ∧
    inspect {bankDoc with quantity:=some (.observed 7)} sent ⟨3,1⟩=.unresolved ∧
    inspect {bankDoc with issueDate:=some 21} sent ⟨3,1⟩≠.nominal 400 := by
  decide
end Dogma.Guarantee.Intake
