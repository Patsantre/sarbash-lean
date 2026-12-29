import Dogma.DepositPossibility
set_option autoImplicit false
namespace Dogma.Deposit.Possibility
open Trials

theorem once (f : File) (d : Contribution) (t : Moment) :
    creditedAtEntry f d t ≤ f.debt.units ∧
    (0 < creditedAtEntry f d t ↔ Effective f d t) := by
  by_cases e : Effective f d t
  · have b : Base f := e.1.elim (fun k => k.1) (fun k => k.1)
    simp [creditedAtEntry,effect_iff,e,b.2.2.1]
  · simp [creditedAtEntry,effect_iff,e]

theorem beforeNotice (f : File) (d : Contribution) (t : Moment) :
    toNotify f d [] t = some (some (f.office.who,f.debt.creditor)) ↔
      0 < creditedAtEntry f d t := by
  rw [notify_iff,(once ..).2]
  constructor
  · rintro ⟨⟨_,h⟩,_⟩; exact h.1
  · exact fun e => ⟨⟨.held,e,⟨.nil,fun _ u => by cases u⟩,rfl⟩,
      by simp [part],rfl,rfl⟩

theorem delayAccess (e l : Bool) :
    byLaw (delay e l)=true ↔ e=true ∨ l=true := by cases e <;> cases l <;> decide

def three := promised (delay true true) .simple
def duplicated := {three with context:={three.context with
  prevents:=[.evasion,.delay,.delay]}}
def noEntry := {tender three with accepted:=false}

theorem multiple :
    byLaw (delay false true)=true ∧ byLaw (delay true false)=true ∧
    byLaw (delay false false)=false ∧ byLaw (hindrance (delay false true) false)=false ∧
    byLaw three=true ∧ compulsory three=true ∧
    creditedAtEntry three (tender three) moment=100 ∧
    grounds duplicated.context=[.evasion,.delay,.delay] ∧
    creditedAtEntry duplicated (tender duplicated) moment=100 ∧
    toNotify duplicated (tender duplicated) [] moment=some (some (40,20)) ∧
    toNotify duplicated (tender duplicated) [advise duplicated] (endDay 6)=some none ∧
    toNotify three noEntry [advise three] (endDay 6)=none ∧
    creditedAtEntry three noEntry (endDay 6)=0 ∧
    compulsory (promised paper .simple)=true ∧
    compulsory (promised {paper with office:=judicial true} .simple)=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Deposit.Possibility
