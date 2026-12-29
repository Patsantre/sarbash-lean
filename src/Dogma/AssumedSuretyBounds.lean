import Dogma.AssumedSuretyFunds
set_option autoImplicit false
namespace Dogma.Assumption.Protection.Backup.Funding




def Fits (c : Context) (rs : List Receipt) (limit principal base n : Nat) :=
  let a := c.text.principalBefore+outlay c rs
  let b := a+c.text.paidElsewhere
  n≤base ∧ n≤limit-b ∧ n≤principal-a ∧
    (n=base ∨ n=limit-b ∨ n=principal-a)

theorem three (c a rs principal limit base n)
    (acc : Account c a rs)
    (kind : c.text.kind=.fixed)
    (p : c.file.security.instrument.principalLimit=some principal)
    (b : a.maximum=some base)
    (k : c.text.contract.totalPaymentLimit=some limit) :
    amount c rs a=some n ↔ Fits c rs limit principal base n := by
  unfold amount
  rw [contract c rs _ k,add _ _ acc.1.2.1]
  simp [tighten,capital,p,kind,b,Fits]
  omega

theorem oneAccount (c a rs b)
    (acc : Account c a rs) (base : a.maximum=some b) :
    ∃ q j,Valid c.file q ∧ Here c.file c.notice q ∧
      reply c.membership c.timing c.file c.notice=some j ∧
      b≤q.balance ∧ (∀ k,c.file.security.instrument.principalLimit=some k → b≤k) := by
  obtain ⟨q,j,u,h,s,rfl⟩ := (title_iff ..).mp acc.2.1
  exact ⟨q,j,u,h,s,maximum _ _ _ _ _ ((extract ..).mpr u) base⟩

theorem emptyCap (c rs a) (p : Account c a rs) (base : a.maximum=some 0) :
    assess c=some {a with maximum:=some 0} := by
  apply (audit ..).mpr
  refine ⟨a,rs,p,?_⟩
  unfold amount
  rw [base]
  cases left c rs <;> cases capital c rs <;> simp [tighten]

theorem unknown (c rs) (a : Answer) (v : a.maximum=none) :
    amount c rs a=none ↔ left c rs≠some 0 ∧ capital c rs≠some 0 := by
  simp only [amount,v]
  cases left c rs with
  | none =>
    cases capital c rs with
    | none => simp [tighten]
    | some n => cases n <;> simp [tighten]
  | some m =>
    cases capital c rs with
    | none => cases m <;> simp [tighten]
    | some n => cases m <;> cases n <;> simp [tighten]
end Dogma.Assumption.Protection.Backup.Funding
