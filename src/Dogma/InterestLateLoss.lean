import Dogma.InterestLossDate
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Overdue.Period.Damage.Entitlement.Record.Later


def Supported (c : Case) (p : Proof) :=
  p.origin=c.book.reason.debt ∧ p.stamp=c.start ∧ p.finding=c.fact.decision ∧
  p.origin.object=.money p.loss.currency ∧ p.loss.id≠p.origin.key ∧
  p.loss.atTime.through p.known=true ∧ p.known.through c.asOf=true ∧
  Redress.Interest (event c) c.asOf p.loss

theorem relevance (c p) : proved (current c) p=true ↔ Supported c p := by
  rw [necessary]
  unfold Supported
  constructor
  · rintro ⟨d,a,b,o,n,t,k,_,r⟩;exact ⟨d,a,b,o,n,t,k,r⟩
  rintro ⟨d,a,b,o,n,t,k,r⟩
  refine ⟨d,a,b,o,n,t,k,?_,r⟩
  change p.loss.atTime.day≤c.asOf.day
  simp only [Moment.through_iff] at t k;omega

def Checked (c : Case) (p : Proof) (e : Finding) :=
  Supported c p ∧ e.proof=p ∧ p.known.through e.date=true ∧ e.date.through c.asOf=true ∧
  e.key≠p.loss.id ∧ e.key≠p.finding ∧ e.key≠c.fact.evidence.uid ∧ e.key≠p.origin.key ∧
  p.loss.id≠p.finding ∧ p.loss.id≠c.fact.evidence.uid ∧ ∀ a∈c.book.payments, a.uid≠e.key

theorem sameProof (c p e) : applies (current c) p e=true ↔ Checked c p e := by
  simp only [applies,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,List.all_eq_true,relevance,and_assoc]
  rfl

theorem entitled (c u f y w p d i n a x) :
    examine c u f y w p d=some (i,.allowed n a x) ↔
      d.original=c.fact ∧ d.cause=c.book.reason.cause ∧ d.onset=c.start ∧
      c.fact.dated.through d.finding.date=true ∧ c.asOf.day≤c.book.complete ∧
      bill .quotation (current c) u f y w=some i ∧ Checked c p d.finding ∧ basis u d.finding=.yes ∧
      n=p.loss.units-i ∧ ∃ k, Received (full c p) c.asOf (receipt c p) k ∧ a=min k n ∧ x=n-k := by
  rw [examine,grounded,sameProof]
  rfl

theorem separate (c u f y w p d i n a x) (start : ready c=true) (cut : Quiet c) :
    examine c u f y w p d=some (i,.allowed n a x) ↔
      matchesCase c d=true ∧ bill .quotation c u f y w=some i ∧
      Checked c p d.finding ∧ basis u d.finding=.yes ∧ n=p.loss.units-i ∧
      ∃ k, Received (full c p) c.asOf (receipt c p) k ∧ a=min k n ∧ x=n-k := by
  rw [entitled]
  by_cases g : c.asOf.day≤c.book.complete
  · rw [sameBill _ _ _ _ _ start g cut]
    simp [matchesCase,and_assoc]
  simp [matchesCase,g,and_assoc]

theorem preserved (c u f y w p d) (start : ready c=true) (cut : Quiet c)
    (was : p.loss.atTime.day≤c.throughDay) :
    examine c u f y w p d=check c u f y w p d := by
  have doc : matchesCase (current c) d=matchesCase c d := rfl
  have legacy : applies (current c) p d.finding=applies c p d.finding := by
    have v : proved (current c) p=proved c p := by
      rw [Bool.eq_iff_iff,relevance,necessary]
      simp [Supported,was]
    unfold applies
    rw [v];rfl
  simp only [examine,check,doc]
  split
  · rename_i ok
    have k : c.asOf.day≤c.book.complete := by
      simp [matchesCase] at ok;exact ok.2
    rw [review,review,sameBill _ _ _ _ _ start k cut]
    unfold rule
    rw [legacy]
    rfl
  rfl

theorem net (c u f y w p d i n a x)
    (h : examine c u f y w p d=some (i,.allowed n a x)) :
    i+a+x=max i p.loss.units ∧ n=a+x ∧ (0<x ↔ i+received c p<p.loss.units) ∧
    (0<n ↔ i<p.loss.units) ∧ (full c p).source=c.book.reason.debt.key ∧
    Redress.consequence (event c) c.asOf p.loss (basis u d.finding==Evidence.yes)=some (full c p) := by
  have link := (entitled ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,qty,r,m,cred,bal⟩ := link
  rw [examine,check,Defects.if_result] at h
  obtain ⟨event,src,_,_,v,eq⟩ := newRight _ _ _ _ _ _ _ _ _ _ _ h.2
  exact ⟨v,by omega,eq,by omega,src,event⟩
end Dogma.Overdue.Period.Damage.Entitlement.Record.Later
