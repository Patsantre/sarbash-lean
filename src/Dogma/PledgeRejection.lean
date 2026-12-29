import Dogma.PledgeHorizon
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current
open Denial Promise



def refusedAt (i : Input) (p : Party) (v : Timing) (s : Size) (t : Moment) : Option Effect :=
  if Denial.read (recipient i p) v .whole t=some .declinedAll then some .declinedAll
  else if Denial.read i v s t=some .declinedOwn then some .declinedOwn
  else none

theorem entire (i p v s t) :
    refusedAt i p v s t=some .declinedAll ↔
      ∃ o, i.offer=some o ∧
        Refusal.good {i.file.payment.primary.b with debtor:=p.now} i.file.payment.i.surety o.request=true ∧
        ∃ d, Identified (recipient i p) v o d t := by
  refine Iff.trans ?_ (Denial.all_iff (recipient i p) v .whole t)
  unfold refusedAt
  split
  · exact iff_of_true rfl (by assumption)
  split <;> simp [*]

theorem afterChange (i p v s t) (ok : refusedAt i p v s t=some .declinedAll) :
    ∃ o, i.offer=some o ∧
      (o.request.offered.what.giver=p.now ∨
       o.request.offered.what.giver=i.file.payment.i.surety ∧ o.request.personal=false) ∧
      o.request.offered.what.recipient=i.file.payment.primary.b.creditor ∧
      o.request.offered.what.units=i.file.payment.primary.b.units ∧
      ∃ d, Identified (recipient i p) v o d t := by
  obtain ⟨o,g,a,b⟩ := (entire ..).mp ok
  simp only [Refusal.good,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true,
    Bool.not_eq_true',and_assoc] at a
  exact ⟨o,g,a.2.2.2.2.1,a.2.2.2.2.2.1,a.2.2.2.2.2.2.2.2,b⟩

theorem limited (i p v s t) :
    refusedAt i p v s t=some .declinedOwn ↔ Denial.read i v s t=some .declinedOwn := by
  by_cases h : Denial.read (recipient i p) v .whole t=some .declinedAll
  · simp [refusedAt,h]
    intro own
    obtain ⟨_,o,a,_,_,_,_,lt,g,_⟩ := (Denial.own_iff ..).mp own
    obtain ⟨u,b,j,_⟩ := (Denial.all_iff ..).mp h
    have eq : o=u := Option.some.inj (a.symm.trans b)
    subst u
    simp only [Refusal.good,Bool.and_eq_true,beq_iff_eq] at g j
    exact Nat.ne_of_lt lt (g.2.symm.trans j.2)
  simp [refusedAt,h]

theorem properParty (i p v s t e) (ok : refusedAt i p v s t=some e) :
    ∃ o, i.offer=some o ∧ (o.request.offered.what.giver=p.now ∨
        o.request.offered.what.giver=i.file.payment.i.surety) := by
  cases e with
  | declinedAll =>
    obtain ⟨o,h,d,_⟩ := afterChange _ _ _ _ _ ok
    exact ⟨o,h,d.imp_right And.left⟩
  | declinedOwn =>
    obtain ⟨_,o,h,d,_⟩ := (Denial.own_iff ..).mp ((limited ..).mp ok)
    exact ⟨o,h,.inr d⟩
end Dogma.Personal.Transfer.Collateral.Damage.Current
