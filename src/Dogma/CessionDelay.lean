import Dogma.CessionObjections
import Dogma.CashObligation
set_option autoImplicit false
namespace Dogma.Cession.Defence


structure Delay where
  key : Key
  debtor : Person
  creditor : Person
  due : Moment
  missingSince : Moment
  stops : Option Moment
  paid : Option Moment
  required : Bool
  notPossibleWithout : Bool
  readyOtherwise : Bool
  money : Bool
  deriving DecidableEq, Repr

def late (d : Delay) (t : Moment) :=
  d.due.earlier t && !(d.paid.any (·.through t))

def obstruction (d : Delay) (t : Moment) :=
  late d t && d.missingSince.through t && !(d.stops.any (·.through t)) &&
    d.required && d.notPossibleWithout && d.readyOtherwise

def Causal (d : Delay) (t : Moment) :=
  d.due.earlier t=true ∧ (∀ p, d.paid=some p → p.through t=false) ∧
  d.missingSince.through t=true ∧ (∀ q, d.stops=some q → q.through t=false) ∧
  d.required=true ∧ d.notPossibleWithout=true ∧ d.readyOtherwise=true

theorem obstacle_iff (d : Delay) (t : Moment) :
    obstruction d t=true ↔ Causal d t := by
  cases w : d.stops <;> cases h : d.paid <;> simp [obstruction,late,Causal,h,w,Option.any,and_assoc]

inductive Meaning where | literal | harmonised
  deriving Repr, DecidableEq

def debtorLate (v : Meaning) (d : Delay) (t : Moment) :=
  late d t && (v == Meaning.literal || !obstruction d t)

theorem distinction (d : Delay) (t : Moment) :
    (debtorLate .literal d t=true ∧ debtorLate .harmonised d t=false) ↔ Causal d t := by
  rw [←obstacle_iff]
  unfold debtorLate obstruction
  cases late d t <;> simp [and_assoc]

inductive Kind where | interest | damagesInterest | principal | other
  deriving Repr, DecidableEq

def free (k : Kind) (d : Delay) (t : Moment) :=
  obstruction d t && d.money && (k == Kind.interest || k == Kind.damagesInterest)

theorem free_iff (k : Kind) (d : Delay) (t : Moment) :
    free k d t=true ↔ Causal d t ∧ d.money=true ∧ (k = .interest ∨ k = .damagesInterest) := by
  simp [free,obstacle_iff,and_assoc]

def response (v : Reading) (s : Mail.State) (b : Mail.Box) (k : Kind) (d : Delay)
    (period available learned submitted t : Moment) :=
  let p : Plea := ⟨d.key,d.debtor,d.creditor,period,available,learned,true⟩
  free k d period && d.due == s.current.terms.due && Foreign.cashBond s.current.b &&
    raised v s b p s.current.b.creditor submitted t

theorem invoke (v : Reading) (s : Mail.State) (b : Mail.Box) (k : Kind) (d : Delay)
    (period available learned submitted t : Moment) :
    response v s b k d period available learned submitted t=true ↔
      Causal d period ∧ d.money=true ∧ (k = .interest ∨ k = .damagesInterest) ∧
      d.due=s.current.terms.due ∧ s.current.b.conduct=.doAct ∧ (∃ c, s.current.b.object=.money c) ∧
      raised v s b ⟨d.key,d.debtor,d.creditor,period,available,learned,true⟩ s.current.b.creditor submitted t=true := by
  simp [response,free_iff,Foreign.cashBond_iff,and_assoc]

theorem notAnotherDue (v) (s : Mail.State) (b k) (d : Delay) (period available learned submitted t)
    (h : d.due≠s.current.terms.due) :
    response v s b k d period available learned submitted t=false := by
  rw [←Bool.not_eq_true,invoke]
  exact fun g => h g.2.2.2.1

end Dogma.Cession.Defence
