import Dogma.LossReductionFile
import Dogma.TaxClaim




set_option autoImplicit false
namespace Dogma.Indemnify.Increase.Tax.Ledger
structure Submission where
  link : Link
  item : Loss
  proof : Refusal
  deriving Repr, DecidableEq
def supportedAt (f : File) (w : Window) (x : Loss) (s : Submission) :=
  s.link==link f.terms && s.item==x && f.testimony==contribution s.proof &&
  relates f.terms f.matter s.proof && matching .direct f.terms f.matter x &&
  w.attribution==Attribution.direct && verified w f.matter [x] &&
  mature w.cut w.extending x && x.restored==0 && decide (0<x.gross) &&
  x.known.through s.proof.finding.atTime && decide (s.proof.amount≤x.gross) &&
  x.known.through (Redress.Fault.record f.close w.seen)

def consider (f : File) (w : Window) (x : Loss) (s : Submission) :=
  if supportedAt f w x s then Record.examine .claimant .causal f w [x] none else none

theorem exact (f w x s n k) (d : k<n) :
    consider f w x s=some (.adjudicated n k) ↔
      supportedAt f w x s=true ∧ Reduced .claimant .causal f w [x] none n k := by
  rw [consider,Defects.if_result,Record.reduced _ _ _ _ _ _ _ _ d]

theorem personal (f w x s z) (h : consider f w x s=some z) :
    s.link=link f.terms ∧ s.item=x ∧ f.testimony=contribution s.proof ∧
    relates f.terms f.matter s.proof=true ∧ matching .direct f.terms f.matter x=true ∧
    s.proof.amount≤x.gross ∧ x.known.through (Redress.Fault.record f.close w.seen)=true := by
  simp only [consider,Defects.if_result,supportedAt,Bool.and_eq_true,
    beq_iff_eq,decide_eq_true_eq,and_assoc] at h
  obtain ⟨a,b,c,d,e,_,_,_,_,_,_,k,l,_⟩ := h
  exact ⟨a,b,c,d,e,k,l⟩

theorem proven (f w x s n k) (d : k<n) (h : consider f w x s=some (.adjudicated n k)) :
    ∃ j, f.act=some j ∧ j.gross=n ∧ j.award=k ∧
      (∃ t, s.proof.document=some t ∧ t.earlier s.proof.denied=true) ∧
      (¬∃ t, s.proof.submitted=some t ∧ t.through s.proof.denied=true) ∧
      s.proof.link=true ∧ 0<s.proof.amount ∧ s.proof.degree=some .deliberate ∧
      s.proof.finding.atTime.through (Redress.Fault.record f.close j.known)=true ∧
      s.proof.finding.fact=.yes := by
  obtain ⟨_,_,t,r,_⟩ := personal _ _ _ _ _ h
  obtain ⟨j,a,_,_,_,_,_,_,_,_,_,_,_,g,_,p,y⟩ := ((exact _ _ _ _ _ _ d).mp h).2
  unfold may at p
  rw [t] at p
  exact ⟨j,a,g,y,(available_iff _ _ _ _ _ r).mp p⟩

theorem noAct (f w x s n z) (h : f.act=none) :
    consider f w x s=some (.awaitingAct n z) ↔
      supportedAt f w x s=true ∧ occurs .both .included f.terms f.matter w.cut=true ∧
        Record.initial f w [x] none=some n ∧ waiting .claimant f n w.seen=z := by
  simp [consider,Defects.if_result,Record.beforeAct,Record.examined,h,Option.any]
end Dogma.Indemnify.Increase.Tax.Ledger
