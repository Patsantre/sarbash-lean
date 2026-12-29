import Dogma.PenaltySeriesReasons


set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 25000
namespace Dogma.Redress.Release.Penalty.Series

theorem stillOwed (m x xs t out e) (ok : inspect m x xs t=some out) (mem : e∈out)
    (u) (before : Moment.through u e.time=true) :
    principal x xs u<x.suit.obligation.units := by
  obtain ⟨_,_,_,_,a⟩ := (found ..).mp ⟨_,ok,mem⟩
  exact Nat.lt_of_le_of_lt (cut_monotone _ _ _ _ before) a.2.1.2

theorem notInstead (m h w x xs t out e u)
    (p : fromHistory m h w x xs t=some out)
    (earlier : Moment.through u e.time=true)
    (paidOff : x.suit.obligation.units≤principal x xs u) : e∉out := by
  intro mem
  exact Nat.not_lt_of_le paidOff (stillOwed m x xs t out e ((from_iff ..).mp p).2.1 mem u earlier)

theorem distinctCauses (m x xs t e) (f : (atPart m x xs t e).reason=.instead) :
    (atPart m x xs t e).originalPaid<x.suit.obligation.units :=
  ((why_iff ..).mp f).2.2.1.2

namespace Trial
def capital (p n : Nat) (sender:=2) (received:=true) : Row :=
  ⟨90+p,4,⟨3,p⟩,7,received,7,sender,3,.money 1,n⟩
def thirty := wire 86 2 30
def repaid := [capital 1 1000,thirty]
def closing (n : Nat) := [wire 81 1 11,capital 2 999,wire 82 3 3,capital 4 n,wire 83 5 16]
def whenPaid := some [Moment.mk 3 2]

theorem principalCases :
    note repaid=some [(.other,30,0,1000),(.originalPaid,0,0,1000)] ∧
    inspect .exact fine repaid Penalty.Tests.cut=some [] ∧ check repaid=some [] ∧
    check repaid (ended 1)=some [] ∧ check [capital 1 999,thirty]=whenPaid ∧
    check [capital 1 1001,thirty]=some [] ∧ check [capital 1 1000 9,thirty]=whenPaid ∧
    check [capital 1 1000 2 false,thirty]=whenPaid ∧
    check (closing 1)=some [] ∧ check (closing 0)=some [⟨3,5⟩] ∧
    check [thirty,capital 3 1000]=whenPaid ∧ check [capital 2 1000,thirty]=none := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Redress.Release.Penalty.Series
