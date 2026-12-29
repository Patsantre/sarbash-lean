import Dogma.AssumptionDefence
import Dogma.AssumptionWills



set_option autoImplicit false
namespace Dogma.Assumption.Roll
open Defence (Time)
def stamp (c : Time) : Moment := ⟨c.day,c.withinDay⟩
def clear (f : Defence.File) (c : Time) :=
  Wills.clear f.agreement f.facts.assents (stamp c)
def AtDate (f : Defence.File) (c : Time) :=
  ∀ e∈f.facts.assents,e.ref=f.agreement.ref → c.before e.effective=false →
    e.signer∈f.agreement.participants

theorem sameCut (c : Time) (x : Wills.Entry) :
    (Wills.moment x).through (stamp c)=true ↔ c.before x.effective=false := by
  simp [Wills.moment,stamp,Moment.through_iff,Obligations.Surety.Moment.before]
  omega

theorem names (f c) : clear f c=true ↔ AtDate f c := by
  rw [clear,Wills.all_iff]
  constructor
  · intro h e m r u
    exact h e.signer ⟨e,m,r,(sameCut ..).mpr u,rfl⟩
  rintro h p ⟨e,m,a,b,rfl⟩
  exact h e m a ((sameCut ..).mp b)

theorem changed (f : Defence.File) (c : Time) (e : Wills.Entry)
    (m : e∈f.facts.assents) (a : e.ref=f.agreement.ref)
    (d : c.before e.effective=false) (other : e.signer∉f.agreement.participants) :
    clear f c=false := by
  cases r : clear f c with
  | false => rfl
  | true => exact (other ((names ..).mp r e m a d)).elim

def useCase {α : Type} (f : Defence.File) (c : Time)
    (x : Except Obligations.DebtAssumption.Problem α) :=
  if clear f c then x else .error .parties

theorem get {α : Type} (f c) (x : Except Obligations.DebtAssumption.Problem α) (y : α) :
    useCase f c x=.ok y ↔ AtDate f c ∧ x=.ok y := by
  cases h : clear f c <;> simp [useCase,h,←names]
end Dogma.Assumption.Roll
