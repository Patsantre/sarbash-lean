import Dogma.PenaltyPeriod
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Redress.Release.Penalty.Series
open Nature (Suit alive)
open Forfeit


structure Award where
  suit : Suit
  fine : Bond
  named : Key
  terms : Substitute.Terms
  currency : Key
structure Part where
  paper : Key
  reached : Bool
  cash : Delivery
  deriving DecidableEq, Repr
abbrev Row := Item Part
def transfer (r : Row) : Item Delivery := ⟨r.uid,r.deal,r.time,r.what.cash⟩
def tape (xs : List Row) (t : Moment) := xs.filter fun e => e.time.through t
def received (xs : List Row) := (xs.filter fun e => e.what.reached).map transfer

def agreed (x : Award) (t : Moment) :=
  let b := x.suit.obligation
  let d := x.fine
  let p := x.terms
  d.key==x.named && d.key != b.key && d.deal==b.deal && d.source==b.key &&
    d.basis==Ground.derived b.key && d.debtor==b.debtor && d.creditor==b.creditor &&
    d.conduct==Mode.doAct && d.object==Object.money x.currency && p.intent==Substitute.Purpose.substitute &&
    p.asset==d.object && !p.title && p.count==d.units && decide (0<p.count) &&
    Substitute.assent b p t && alive x.suit p.atTime

def Named (x : Award) (t : Moment) :=
  let b := x.suit.obligation
  let d := x.fine
  let p := x.terms
  d.key=x.named ∧ d.key≠b.key ∧ d.deal=b.deal ∧ d.source=b.key ∧
    d.basis=.derived b.key ∧ d.debtor=b.debtor ∧ d.creditor=b.creditor ∧
    d.conduct=.doAct ∧ d.object=.money x.currency ∧ p.intent=.substitute ∧
    p.asset=d.object ∧ p.title=false ∧ p.count=d.units ∧ 0<p.count ∧
    Substitute.Mutual b p t ∧ alive x.suit p.atTime=true

theorem named (x t) : agreed x t=true ↔ Named x t := by
  simp [agreed,Named,Substitute.mutual_iff,and_assoc]

def credited (x : Award) (r : Row) :=
  r.what.reached && x.fine.direct (transfer r)

def Really (x : Award) (r : Row) :=
  r.what.reached=true ∧ Qualifies x.fine (transfer r)
theorem credited_iff (x r) : credited x r=true ↔ Really x r := by
  simp [credited,Really,direct_iff]

def earmarked (x : Award) (r : Row) :=
  r.what.paper==x.terms.key && x.terms.atTime.through r.time

def attributed (x : Award) (xs : List Row) (t : Moment) :=
  (tape xs t).all fun r => !credited x r || earmarked x r

def Earmarked (x : Award) (xs : List Row) (t : Moment) :=
  ∀ r∈xs, r.time.through t=true → Really x r →
    r.what.paper=x.terms.key ∧ x.terms.atTime.through r.time=true

theorem attributed_iff (x xs t) : attributed x xs t=true ↔ Earmarked x xs t := by
  simp only [attributed,Earmarked,tape,List.all_eq_true,List.mem_filter]
  constructor
  · intro h r m p q
    have u := h r ⟨m,p⟩
    simpa [earmarked,(credited_iff ..).mpr q] using u
  intro h r i
  cases c : credited x r with
  | false => rfl
  | true => simpa [earmarked] using h r i.1 i.2 ((credited_iff ..).mp c)

def paid (x : Award) (xs : List Row) (t : Moment) :=
  volume x.fine t (received xs)
def prior (x : Award) (xs : List Row) (t : Moment) :=
  volume x.fine t ((received xs).filter fun e => e.time.earlier t)

inductive Measure where
  | exact | withExcess
  deriving Repr, DecidableEq


def principal (x : Award) (xs : List Row) (t : Moment) :=
  volume x.suit.obligation t (received xs)

def passes (m : Measure) (x : Award) (xs : List Row) (e : Row) :=
  let n := paid x xs e.time
  credited x e && alive x.suit e.time && decide (principal x xs e.time<x.suit.obligation.units) &&
  attributed x xs e.time &&
  decide (prior x xs e.time<x.fine.units) && decide (x.fine.units≤n) &&
  (m==.withExcess || x.fine.units==n)

def Crosses (m : Measure) (x : Award) (xs : List Row) (e : Row) :=
  Really x e ∧ (alive x.suit e.time=true ∧ principal x xs e.time<x.suit.obligation.units) ∧
  Earmarked x xs e.time ∧
  prior x xs e.time<x.fine.units ∧ x.fine.units≤paid x xs e.time ∧
  (m=.withExcess ∨ x.fine.units=paid x xs e.time)

theorem crosses (m x xs e) : passes m x xs e=true ↔ Crosses m x xs e := by
  simp [passes,Crosses,credited_iff,attributed_iff,and_assoc]

def inspect (m : Measure) (x : Award) (xs : List Row) (t : Moment) : Option (List Row) :=
  if Trace.ordered (tape xs t) then
    some (if agreed x t then (tape xs t).filter (passes m x xs) else [])
  else none

theorem found (m x xs t e) :
    (∃ out, inspect m x xs t=some out ∧ e∈out) ↔
      Trace.Admissible (tape xs t) ∧ Named x t ∧ e∈xs ∧ e.time.through t=true ∧ Crosses m x xs e := by
  rw [←Trace.ordered_iff,←named]
  cases h : Trace.ordered (tape xs t) <;> cases a : agreed x t <;>
    simp [inspect,h,a,List.mem_filter,crosses,tape,and_assoc] at *
end Dogma.Redress.Release.Penalty.Series
