import Dogma.DamagesComplete
set_option autoImplicit false
set_option maxHeartbeats 4850000
namespace Dogma.Injury.Selection.Incentive
open Obligations.Penalty (DamagesRule)
open Forfeit.Court.Total (Pair)
open Redress

def compatible (t : Event) (s : Moment) (es : List (Item Action)) (src : Option Source) :=
  knownSource src && accepts s es && decide (t.obligation.debtor ≠ t.obligation.creditor)

def Compatible (t : Event) (s : Moment) (es : List (Item Action)) (src : Option Source) :=
  (∀ z, src=some z → ∃ b, z.applies.allows b=true) ∧
  (∃ r, BasisFor s es r) ∧ t.obligation.debtor ≠ t.obligation.creditor

theorem compatible_iff (t s es src) : compatible t s es src=true ↔ Compatible t s es src := by
  have z : knownSource src=true ↔ (∀ w, src=some w → ∃ b, w.applies.allows b=true) := by
    cases src <;> simp [knownSource,Option.all,← fill]
  simp only [compatible,Compatible,Bool.and_eq_true,z,existsFirst,decide_eq_true_eq,and_assoc]

theorem onPetition (reading v t s history x src e a ps n) :
    secured reading v t s history x src e a ps n=true ↔
    firstCase t x.time s history=true ∧ Compatible t s (history++[x]) src ∧
    certain reading v t s history x src e a ps n=true := by
  rw [← compatible_iff]
  change (_ && compatible t s (history++[x]) src && _) = true ↔ _
  simp only [Bool.and_eq_true,and_assoc]

theorem everyAct (t s es src) (k : Compatible t s es src)
    (a : Item Action) (h : a ∈ es) :
    a.time.through a.what.known=true ∧ ∃ b, (evidence s a).allows b=true := by
  have g : accepts s es=true := (existsFirst ..).mpr k.2.1
  have f : evidence s a ≠ .conflict := by
    simpa using (List.all_eq_true.mp g) a h
  refine ⟨?_,(fill _).mp f⟩
  cases v : a.time.through a.what.known
  · simp [evidence,v] at f
  · rfl

theorem omission (t s es src) (k : Compatible t s es src)
    (keep : Item Action → Bool) : Compatible t s (es.filter keep) src :=
  ⟨k.1,(existsFirst ..).mp (subset s es keep ((existsFirst ..).mpr k.2.1)),k.2.2⟩
end Dogma.Injury.Selection.Incentive
