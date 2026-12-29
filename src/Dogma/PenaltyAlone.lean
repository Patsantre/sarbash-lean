import Dogma.PenaltySameCash
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Redress.Release.Penalty.Series
open Nature (Suit alive)
open Forfeit
def award (h : History) (x : Clause) : Award := ⟨x.suit,sanction h x,x.named,x.terms,x.currency⟩
def row (x : Clause) : Row := ⟨x.cash.uid,x.cash.deal,x.cash.time,x.paper,x.reached,x.cash.what⟩

theorem singleton (x : Award) (r : Row) (t : Moment) :
    inspect .exact x [r] t=some [r] ↔
    Named x t ∧ r.time.through t=true ∧ Really x r ∧ alive x.suit r.time=true ∧
    r.what.paper=x.terms.key ∧ x.terms.atTime.through r.time=true ∧ r.what.cash.units=x.fine.units := by
  constructor
  · intro h
    obtain ⟨_,nm,_,tim,cr⟩ := (found ..).mp ⟨_,h,.head _⟩
    have through : r.time.through r.time=true := by simp [Moment.through]
    have paper := cr.2.2.1 r (.head _) through cr.1
    have total := ((received_iff ..).mpr (exactSum _ _ _ cr))
    refine ⟨nm,tim,cr.1,cr.2.1.1,paper.1,paper.2,?_⟩
    simpa [received,cr.1.1,volume,show (transfer r).time.through r.time=true from through,
      (direct_iff ..).mpr cr.1.2] using total
  rintro ⟨nm,tim,auth,al,pk,sent,units⟩
  have through : (transfer r).time.through r.time=true := by simp [transfer,Moment.through]
  have lt : (transfer r).time.earlier r.time=false := by simp [transfer,Moment.earlier]
  have cost : paid x [r] r.time=x.fine.units := by
    simp [paid,received,auth.1,volume,through,(direct_iff ..).mpr auth.2]
    exact units
  have yes : passes .exact x [r] r=true := by
    apply (crosses ..).mpr
    have pos : 0<x.fine.units := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,amt,p,_⟩ := nm
      exact amt ▸ p
    have rem : principal x [r] r.time<x.suit.obligation.units := by
      have other : x.suit.obligation.direct (transfer r)=false := by
        apply Bool.eq_false_iff.mpr
        intro k
        exact nm.2.1 (auth.2.2.1.symm.trans ((direct_iff ..).mp k).2.1)
      simp [principal,received,auth.1,volume,other]
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,g,_⟩ := nm
      exact g.2.2.2.2.2.2
    refine ⟨auth,⟨al,rem⟩,?_,?_,Nat.le_of_eq cost.symm,Or.inr cost.symm⟩
    · intro e m _ _;simp at m;subst e;exact ⟨pk,sent⟩
    simpa [prior,received,auth.1,lt,volume] using pos
  simp [inspect,tape,tim,Trace.ordered,(named ..).mpr nm,yes]

theorem alone (h w x t) :
    fromHistory .exact h w (award h x) [row x] t=some [row x] ↔
    Assessed h w (award h x) [row x] t ∧
    Named (award h x) t ∧ x.cash.time.through t=true ∧ Really (award h x) (row x) ∧
      alive x.suit x.cash.time=true ∧ x.paper=x.terms.key ∧ x.terms.atTime.through x.cash.time=true ∧
      x.cash.what.units=x.terms.count ∧
      (x.cash.time.day=h.observe.day ∨ x.cash.time.day=h.observe.day+1) := by
  rw [from_iff,singleton]
  simp [and_assoc,award,row,sanction,Forfeit.debt]
end Dogma.Redress.Release.Penalty.Series
