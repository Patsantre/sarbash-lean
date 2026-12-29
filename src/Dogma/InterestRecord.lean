import Dogma.InterestEntitlement



set_option autoImplicit false
namespace Dogma.Overdue.Period.Damage.Entitlement.Record
structure Document where
  finding : Finding
  original : GroundProof.Finding
  cause : Cause
  onset : Moment
  deriving Repr, DecidableEq
def matchesCase (c : Case) (d : Document) :=
  d.original==c.fact && d.cause==c.book.reason.cause && d.onset==c.start &&
  c.fact.dated.through d.finding.date && decide (c.asOf.day≤c.book.complete)

def check (c u f y w p) (d : Document) :=
  if matchesCase c d then review c u f y w p d.finding else none

theorem grounded (c u f y w p d i n a x) :
    check c u f y w p d=some (i,.allowed n a x) ↔
      d.original=c.fact ∧ d.cause=c.book.reason.cause ∧ d.onset=c.start ∧
      c.fact.dated.through d.finding.date=true ∧ c.asOf.day≤c.book.complete ∧
      bill .quotation c u f y w=some i ∧ applies c p d.finding=true ∧ basis u d.finding=.yes ∧
        n=p.loss.units-i ∧ ∃ k, Received (full c p) c.asOf (receipt c p) k ∧ a=min k n ∧ x=n-k := by
  simp only [check,Defects.if_result,matchesCase,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,Entitlement.exact,and_assoc]

theorem fixed (c u f y w p d x c' u' f' y' w' p' x')
    (h : check c u f y w p d=some x) (k : check c' u' f' y' w' p' d=some x') :
    c.fact=c'.fact ∧ c.book.reason.cause=c'.book.reason.cause ∧ c.start=c'.start := by
  simp only [check,Defects.if_result,matchesCase,Bool.and_eq_true,beq_iff_eq,and_assoc] at h k
  exact ⟨h.1.symm.trans k.1,h.2.1.symm.trans k.2.1,h.2.2.1.symm.trans k.2.2.1⟩
end Dogma.Overdue.Period.Damage.Entitlement.Record
