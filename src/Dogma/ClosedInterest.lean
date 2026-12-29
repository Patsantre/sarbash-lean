import Dogma.ClosedAccount
set_option autoImplicit false
namespace Dogma.Redress.ForcedUse.Bank
open Delay

def Informed (x : Loan) (t : Moment) :=
  ∃ m, x.message=some m ∧ correct x m=true ∧ (usable x m).through t=true

theorem blocks (x n t) (h : form x=true) (seen : t.through x.cut=true) :
    prevents (calendar x) n t=true ↔ n<(bond x).units ∧ enough x=true ∧ x.sole=true ∧
      (beginAt x).through t=true ∧ ¬Informed x t := by
  have cover : (span x).part.fits (bond x).units=true := by
    have pos := (borrower x h).2.2
    simp [span,Part.fits,pos]
  simp only [span] at cover
  have k : prevents (calendar x) n t=true ↔
      blocked x=true ∧ n<(bond x).units ∧ (beginAt x).earlier (finish x)=true ∧
        (beginAt x).through t=true ∧ t.earlier (finish x)=true := by
    cases b : blocked x <;>
      simp [prevents,calendar,b,affects,ongoing,cover,span,Part.covers,and_assoc]
  rw [k,omission x h]
  unfold Informed
  rw [← learned x t seen]
  simp only [Moment.through_iff,Moment.before_iff]
  constructor
  · rintro ⟨⟨a,b,_⟩,i,_,s,p⟩
    exact ⟨i,a,b,s,by omega⟩
  · rintro ⟨i,a,b,s,p⟩
    exact ⟨⟨a,b,by omega⟩,i,by omega,s,by omega⟩

theorem afterNotice (x : Loan) (h : inOrder x=true)
    (e : Item Delivery) (paid : asOf x=some e) :
    Qualifies (bond x) e ∧ e.what.units≤(bond x).units ∧
    (beginAt x).through e.time=true ∧ Informed x e.time ∧
    (∃ m, x.message=some m ∧ m.uid≠e.uid ∧ m.time.earlier e.time=true) := by
  have knownTime : e.time.through x.cut=true := by
    cases a : x.paid with
    | none => simp [asOf,a,Option.filter] at paid
    | some w =>
      cases q : w.time.through x.cut <;> simp [asOf,a,Option.filter,q] at paid
      exact paid ▸ q
  simp [inOrder,paid,Option.all,Option.any,Informed,direct_iff,learned x _ knownTime,and_assoc] at h
  cases j : x.message <;> simp [Informed,j] at h ⊢
  exact h

theorem freeBoth (v x n t ground) (h : form x=true) (p : inOrder x=true)
    (started : x.received.through t=true) (seen : t.through x.cut=true) (i : n<(bond x).units) (cash : enough x=true)
    (only : x.sole=true) (now : (beginAt x).through t=true) (no : ¬Informed x t) :
    inquiry v x n t ground=some (false,false) := by
  have b := (blocks x n t h seen).mpr ⟨i,cash,only,now,no⟩
  obtain ⟨s,f⟩ := stopped _ _ _ b (Interests.scope v) ground
  have proper : Foreign.cashBond (bond x)=true ∧ (bond x).debtor≠(bond x).creditor := by
    exact ⟨(borrower x h).1,Ne.symm (borrower x h).2.1⟩
  have name : (calendar x).debt=x.relation.bond := rfl
  simp only [inquiry,h,p,started,seen,decide_eq_true i,if_true,Interests.report,f,s]
  simp [name,← show bond x=x.relation.bond from rfl,proper.1,proper.2]

end Dogma.Redress.ForcedUse.Bank
