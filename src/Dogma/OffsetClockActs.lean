import Dogma.OffsetClockPrior
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Offset.Clock
open Register Register.Audit

def sheet (t : Terms) := Register.Copy.mk 8 (notified t).d.notice.what
def credited (t : Terms) : Line := ⟨2,.paid 17 t.amount,none⟩
def applied (n : Nat) : Line := ⟨3,.net 8 18 17 n,none⟩

theorem mature (t) (h : Regular t) (a : 0<t.asks) :
    Hearing.verdict ({} : Register.Policy).law
      (stamped (notified t) (sheet t) (delivery t)) t.receipt=.yes := by
  have transmitted := h.sent
  have first := (Moment.through_iff ..).mp h.first
  have second := (Moment.through_iff ..).mp h.sent
  have rel : (fromLife start).through t.receipt=true := by rw [Moment.through_iff];omega
  have own : t.receipt.through t.receipt=true := by simp [Moment.through]
  let f := stamped (notified t) (sheet t) (delivery t)
  have valid : Hearing.Test ({} : Register.Policy).law f t.receipt true := by
    refine ⟨rfl,rfl,fun _ => rfl,?_,⟨rfl,Or.inl rfl⟩,rfl,Or.inl ⟨9,rfl⟩,t.receipt,
      rfl,transmitted,own,h.active,rel,?_⟩
    · exact ⟨rfl,rfl,rfl,rfl,rfl,show (2:Nat)≠1 by decide,show (2:Nat)≠1 by decide,show (18:Nat)≠17 by decide,rfl,rfl,a⟩
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)),Or.inr (Or.inr (Or.inl rfl)),rfl,rfl,
        (by rintro ⟨_,eq,_⟩; contradiction),Or.inl (by rintro ⟨_,eq,_⟩;contradiction)⟩
  have seen := (Hearing.threshold_iff ..).mpr valid
  change Evidence.conclude [true] (Hearing.threshold ({} : Register.Policy).law f t.receipt)=_
  simp [Evidence.conclude,seen]

theorem payRow (t) (h : Regular t) (s : Register.Ledger) (fits : used s 17+t.amount≤t.debt) :
    Audit.row (cabinet t) (registry t) {} s (transfer t)=.ok (credited t) := by
  have early : (fromLife start).through (fromLife (payment t))=true := by
    simp [Moment.through,h.pay]
  have amount := h.amount
  have bound : t.amount≤t.debt-used s 17 := by omega
  rw [row_iff,okRow]
  refine ⟨rfl,⟨?_,?_⟩,rfl,rfl⟩
  · apply (cash_iff (registry t) s (transfer t) ⟨17,2,1,.money 9,t.amount⟩ (credited t).action).mpr
    refine ⟨(notified t).d.passive,fromLife start,rfl,rfl,
      ⟨rfl,rfl,fun u h => nomatch h⟩,early,?_,bound,rfl⟩
    exact ⟨rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,amount⟩
  · change decide (0<t.amount ∧ used s 17+t.amount≤t.debt)=true
    exact decide_eq_true ⟨amount,fits⟩

theorem netRow (t) (h : Regular t) (s : Register.Ledger)
    (noneActive : used s 18=0) (newAct : s.seen 8=false)
    (n) (posted : n=size t (used s 17)) (positive : 0<n) :
    Audit.row (cabinet t) (registry t) {} s (delivery t)=.ok (applied n) := by
  have claim : 0<t.asks := by unfold size at posted;omega
  apply (Mandate.entry_iff ..).mpr
  refine ⟨?_,108,1,sheet t,notified t,Mandate.expected (notified t),rfl,rfl,rfl,rfl,rfl,
    ⟨rfl,rfl,fun _ k => nomatch k⟩,⟨rfl,rfl,fun _ k => nomatch k⟩,?_,⟨rfl,rfl⟩⟩
  · change (!s.seen 8 && true && decide (0<n ∧ used s 18+n≤t.face) &&
      decide (0<n ∧ used s 17+n≤t.debt))=true
    simp [newAct,noneActive,positive]
    unfold size at posted
    omega
  · refine ⟨⟨rfl,rfl,rfl,rfl,h.sent,rfl,newAct,rfl⟩,rfl,rfl,rfl,mature _ h claim,?_⟩
    change Portions.Spread (t.face-used s 18) (t.debt-used s 17) t.asks n
    unfold size at posted
    unfold Portions.Spread
    omega
end Dogma.Offset.Clock
