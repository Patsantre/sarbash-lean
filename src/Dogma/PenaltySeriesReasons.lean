import Dogma.PenaltySeriesTests
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Redress.Release.Penalty.Series
open Nature (Suit alive)
open Forfeit
inductive Reason where
  | notReceived | other | noAccord | alreadyEnded | originalPaid | misplaced | alreadyPaid | part | excess | instead
  deriving Repr, DecidableEq

def why (m : Measure) (x : Award) (xs : List Row) (t : Moment) (e : Row) : Reason :=
  if !e.what.reached then .notReceived
  else if !(x.fine.direct (transfer e)) then .other
  else if !(agreed x t) then .noAccord
  else if !(alive x.suit e.time) then .alreadyEnded
  else if x.suit.obligation.units≤principal x xs e.time then .originalPaid
  else if !(attributed x xs e.time) then .misplaced
  else if x.fine.units≤prior x xs e.time then .alreadyPaid
  else if paid x xs e.time<x.fine.units then .part
  else if m=.withExcess ∨ x.fine.units=paid x xs e.time then .instead
  else .excess

theorem why_iff (m x xs t e) :
    why m x xs t e=.instead ↔ Named x t ∧ Crosses m x xs e := by
  rw [←named]
  unfold Crosses Really
  rw [←direct_iff,←attributed_iff]
  simp only [why,Bool.not_eq_true]
  repeat' first | split | simp_all [Nat.not_le,Nat.not_lt] | omega

structure Finding where
  event : Row
  reason : Reason
  sanction : Account
  originalPaid : Nat
  deriving Repr, DecidableEq
def atPart (m : Measure) (x : Award) (xs : List Row) (t : Moment) (e : Row) : Finding :=
  ⟨e,why m x xs t e,balance x.fine e.time (received xs),volume x.suit.obligation e.time (received xs)⟩

def explain (m x xs t) :=
  if Trace.ordered (tape xs t) then some ((tape xs t).map (atPart m x xs t)) else none

theorem beside (m x xs t e) :
    (∃ rs, explain m x xs t=some rs ∧ atPart m x xs t e∈rs ∧ (atPart m x xs t e).reason=.instead)
      ↔ ∃ out, inspect m x xs t=some out ∧ e∈out := by
  rw [found,←Trace.ordered_iff]
  change (∃ rs, _ ∧ _ ∧ why m x xs t e=.instead) ↔ _
  cases h : Trace.ordered (tape xs t)
  · simp [explain,h]
  simp only [explain,h,if_true,Option.some.injEq,why_iff,true_and]
  constructor
  · rintro ⟨_,rfl,mem,a,b⟩
    obtain ⟨r,p,q⟩ := List.mem_map.mp mem
    have rr : r=e := congrArg Finding.event q
    subst r
    exact ⟨a,(List.mem_filter.mp p).1,(List.mem_filter.mp p).2,b⟩
  rintro ⟨a,u,g,b⟩
  exact ⟨_,rfl,List.mem_map_of_mem _ (List.mem_filter.mpr ⟨u,g⟩),a,b⟩

namespace Trial
def note (xs : List Row) (x := fine) (m:=Measure.exact) :=
  (explain m x xs Penalty.Tests.cut).map fun ys =>
    ys.map fun b => (b.reason,b.sanction.openAmount,b.sanction.extra,b.originalPaid)
theorem explanations :
    note both=some [(.part,17,0,0),(.instead,0,0,0)] ∧
    note [otherPaper,finish]=some [(.misplaced,17,0,0),(.misplaced,0,0,0)] ∧
    note both ordinary=some [(.noAccord,17,0,0),(.noAccord,0,0,0)] ∧
    note (both++[late])=some [(.part,17,0,0),(.instead,0,0,0),(.alreadyPaid,0,2,0)] ∧
    note [first,extra]=some [(.part,17,0,0),(.excess,0,3,0)] ∧
    note [first,extra] fine .withExcess=some [(.part,17,0,0),(.instead,0,3,0)] := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Redress.Release.Penalty.Series
