import Dogma.AssumedPrice


set_option autoImplicit false
namespace Dogma.Assumption.Defence.Aged
open Obligations.DebtAssumption
open Obligations.ClaimTransfer (Enforceability)
abbrev Plea := LimitationPlea Key Person

def falls (f : Defence.File) (c : Time) (start : Option Time) (p : Plea) :=
  p.debt=f.agreement.ref.debt ∧ p.plaintiff=f.agreement.ref.creditor ∧
  p.respondent=f.agreement.ref.incoming ∧ c.before p.raised=false ∧
  ∃ d,start=some d ∧ p.raised.before d=false

def Filed (f : Defence.File) (c : Time) (m : Option Time) :=
  ∃ p ∈ f.pleas,falls f c m p

def found (f : Defence.File) (c : Time) (m : Option Time) :=
  f.pleas.any fun p => p.debt==f.agreement.ref.debt &&
    p.plaintiff==f.agreement.ref.creditor && p.respondent==f.agreement.ref.incoming &&
    !c.before p.raised && m.any (fun d => !p.raised.before d)

theorem matching (f c m) : found f c m=true ↔ Filed f c m := by
  cases m <;> simp [found,Filed,falls,List.any_eq_true,Option.any,and_assoc]

theorem individual (f : Defence.File) (c : Time) (m : Option Time)
    (ne : f.agreement.ref.incoming≠f.agreement.ref.original) :
    f.statusFor f.agreement.ref.incoming c m =
      ({f.debt.exercise with pleadedOn:=if found f c m then some c.day else none}).onDay c.day := by
  simp [Obligations.DebtAssumption.File.statusFor,ne,found]

def Ripe (f : Defence.File) (c : Time) :=
  let t:=f.debt.exercise
  t.condition=none ∧ (∃ w,t.maturity.schedule t.calendar c.day=.determined w ∧ w.last≤c.day)

def Expired (f : Defence.File) (c : Time) :=
  ∃ day,f.debt.exercise.firstDayTimeBarred=some day ∧ day≤c.day

theorem effect (f : Defence.File) (c : Time) (m : Option Time)
    (ne : f.agreement.ref.incoming≠f.agreement.ref.original) (due : Ripe f c) :
    (f.statusFor f.agreement.ref.incoming c m=.timeBarred ↔ Expired f c ∧ Filed f c m) ∧
    (f.statusFor f.agreement.ref.incoming c m=.enforceable ↔ ¬(Expired f c ∧ Filed f c m)) := by
  obtain ⟨a,w,s,g⟩ := due
  rw [individual _ _ _ ne,←matching]
  cases e : f.debt.exercise.firstDayTimeBarred <;> cases found f c m <;>
    simp [Obligations.ClaimTransfer.ExerciseTerms.onDay,Option.any,Expired,a,s,e,Id.run,
      Nat.not_lt_of_ge g] <;> split <;> simp_all <;> omega

theorem already (f : Defence.File) (d c : Time)
    (past : ∃ day,f.debt.exercise.firstDayTimeBarred=some day ∧ day≤d.day)
    (cut : c.before d=false) : Expired f c := by
  obtain ⟨day,j,r⟩ := past
  refine ⟨day,j,?_⟩
  simp [Obligations.Surety.Moment.before] at cut
  omega
theorem complete (f : Defence.File) (who : Person) (c : Time) (m : Option Time)
    (due : Ripe f c) : f.statusFor who c m ≠ .evidenceMissing := by
  obtain ⟨a,w,s,g⟩ := due
  have h (z : Option Nat) : ({f.debt.exercise with pleadedOn:=z}).onDay c.day≠.evidenceMissing := by
    simp [Obligations.ClaimTransfer.ExerciseTerms.onDay,Id.run,a,s,Nat.not_lt_of_ge g]
    split <;> decide
  exact h _

abbrev Trial := Claims Person Nat
def decided (f : Defence.File) (c u : Time) (cap : Option Nat) :=
  (Roll.useCase f c (f.claims c u (fun _ => id) none cap)).toOption.map fun h =>
     (h.remaining,h.incomingMaturity,h.againstIncoming)

theorem parties (f c u cap y) (ok : decided f c u cap=some y) : Roll.AtDate f c := by
  cases g : Roll.clear f c with
  | false => simp [decided,Roll.useCase,g,Except.toOption] at ok
  | true => exact (Roll.names ..).mp g

def demand (f : Defence.File) (m : Nat) :=
  Obligations.Money.paymentDuty f.agreement.ref.incoming f.agreement.ref.creditor id m



theorem remaining (f : Defence.File) (c u : Time) (cap : Option Nat)
    (r : Running Key Person f.debt.claim.quantity) (d : Decision)
    (ok : f.atTime c u=.ok (r,d)) (due : Ripe f c) (owes : d.mode.owesIncoming=true)
    (names : Roll.AtDate f c) :
    let s := f.statusFor f.agreement.ref.incoming c d.effective
    let n := r.account.remaining
    decided f c u cap=some (n,s,if s=.enforceable then demand f (cap.elim n (min n)) else none) := by
  have h := complete f f.agreement.ref.original c d.effective due
  simp [Mode.owesIncoming] at owes
  by_cases mode : d.mode=.subsidiary <;>
    by_cases allowed : f.statusFor f.agreement.ref.incoming c d.effective=.enforceable <;>
    simp [decided,Roll.useCase,(Roll.names ..).mpr names,Obligations.DebtAssumption.File.claims,ok,bind,Except.bind,
      pure,Except.pure,h,owes,Except.toOption,demand,mode,allowed,
      Obligations.Money.paymentDuty,Mode.owesIncoming]

theorem after (f : Defence.File) (c u : Time) (cap : Option Nat)
    (r : Running Key Person f.debt.claim.quantity) (d : Decision) (start : Time)
    (ok : f.atTime c u=.ok (r,d)) (due : Ripe f c) (owes : d.mode.owesIncoming=true)
    (ne : f.agreement.ref.incoming≠f.agreement.ref.original)
    (names : Roll.AtDate f c) (change : d.effective=some start) (cut : c.before start=false)
    (past : ∃ day,f.debt.exercise.firstDayTimeBarred=some day ∧ day≤start.day) :
    let n := r.account.remaining
    (decided f c u cap=some (n,.timeBarred,none) ↔ Filed f c (some start)) ∧
    (decided f c u cap=some (n,.enforceable,demand f (cap.elim n (min n))) ↔
       ¬Filed f c (some start)) := by
  dsimp only
  rw [remaining _ _ _ _ _ _ ok due owes names,change]
  have m := effect f c (some start) ne due
  have v := already f start c past cut
  by_cases b : Filed f c (some start)
  · simp [(m.1).mpr ⟨v,b⟩,b]
  · simp [(m.2).mpr (fun j => b j.2),b]
end Dogma.Assumption.Defence.Aged
