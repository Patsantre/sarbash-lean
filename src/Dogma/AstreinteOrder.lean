import Dogma.WorkPositive
import Dogma.AstreinteClock





set_option autoImplicit false
namespace Dogma.Redress.Nature.Decree

theorem judgment (p x n) : ordered p (Choice.candidate x n)=true ↔
    Choice.JudgmentExists p x.case := by
  change Choice.intact p x=true ↔ _
  exact Choice.existing ..

theorem pressure (p c j) (a : authorized p c j=true) :
    accepts p j.suit j.date .money=true ∧ j.orderInKind=true ∧
    j.suit.obligation.debtor≠j.suit.obligation.creditor ∧
    j.suit.obligation.key≠j.number := by
  obtain ⟨x,y,h,s,d,_⟩ := (authorized_iff ..).mp a
  exact ⟨(economic ..).mpr ⟨s,h⟩,d,x,y⟩

theorem actual (p c j t xs n) :
    collect p c j t xs=some n ↔
      Trace.Admissible xs ∧ ordered p j=true ∧ j.date.through t=true ∧
      (j.granted=true → authorized p c j=true) ∧
      charge p c j t.day -
        volume (penaltyObligation p c j t.day) t (xs.filter fun e => decide (j.start<e.time.day))=n := by
  unfold collect
  simp only [←Trace.ordered_iff]
  cases Trace.ordered xs <;> cases ordered p j <;> cases j.date.through t <;>
    cases j.granted <;> cases authorized p c j <;> simp [penaltyObligation]

theorem empty (p c j) (t : Moment) (xs) (h : j.suit.obligation.units=0) :
    ordered p j=false ∧ authorized p c j=false ∧ charge p c j t.day=0 ∧
      collect p c j t xs=none := by
  have g : ordered p j=false := by simp [ordered,h]
  simp [g,authorized,charge,collect]

theorem check (p c j t xs n) (h : collect p c j t xs=some n) :
    accepts p j.suit j.date .money=true ∧ j.orderInKind=true ∧
      (0<n → j.granted=true ∧ authorized p c j=true) := by
  obtain ⟨_,q,_,g,l⟩ := (actual ..).mp h
  simp only [ordered,Bool.and_eq_true,decide_eq_true_eq,admits_iff] at q
  refine ⟨(economic ..).mpr ⟨q.1.2,q.1.1.2⟩,q.2,?_⟩
  intro positive
  have m : 0<charge p c j t.day := by omega
  obtain ⟨_,v,_⟩ := (charge_iff ..).mp m
  exact ⟨v,g v⟩

namespace Tests
open Replacement.Action (trade)
open Trials (reading)
def j (n : Nat) := Choice.candidate (trade n) 11
def account (u : Judgment) (d:=12) :=
  (authorized reading .principles u,charge reading .principles u d,
    collect reading .principles u ⟨d,0⟩ [])

theorem direct :
    account (j 0)=(false,0,none) ∧ account (j 1)=(true,33,some 33) ∧
    account {j 1 with orderInKind:=false}=(false,0,none) ∧
    account (Choice.candidate (trade 1) 0)=(false,0,some 0) ∧
    account (j 1) 9=(true,0,some 0) ∧
    account {j 1 with motion:=none}=(false,0,none) ∧
    account {j 1 with number:=7}=(false,0,none) := by
  repeat' first | apply And.intro | rfl

def monetary (n : Nat) :=
  {j n with suit:=Trials.claim {Cases.part with object:=.money 1,units:=n}}
theorem money :
    account (monetary 0)=(false,0,none) ∧
    account (monetary 1)=(true,33,some 33) ∧
    account {monetary 1 with suit:=Trials.claim {Cases.part with debtor:=3}}=(false,0,none) := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Redress.Nature.Decree
