import Dogma.ReserveProspect
set_option autoImplicit false
namespace Dogma.Reserve.Prospect

def balances (s : Terms) (x : File) (r : Reading) (v : Illustration) (t : Moment) :=
  (applyTo s x r v t).map fun z =>
    (z,(Position.owed x.due z).remaining,x.funding.sent-z)

theorem reduction (s x r v t z n m) :
    balances s x r v t=some (z,n,m) ↔
    provision s x t=true ∧
    ((Used r v x t ∧ z=min x.funding.sent x.due.amount) ∨
      (¬ Used r v x t ∧ z=0)) ∧
    n+z=x.due.amount ∧ m+z=x.funding.sent := by
  rw [← covered_iff]
  cases p : provision s x t with
  | false => simp [balances,applyTo,p]
  | true =>
    cases h : covered r v x t <;>
      simp [balances,applyTo,p,draw,h,(Position.archived ..).1] <;> omega

theorem condition (s x v z n m) (p : 0<z) :
    balances s x .automatic v x.trigger.atTime=some (z,n,m) ↔
    provision s x x.trigger.atTime=true ∧
    occurs x.pact x.funding x.trigger x.trigger.atTime=true ∧
    x.born.through x.trigger.atTime=true ∧ allows v x.due x.loss=true ∧
    min x.funding.sent x.due.amount=z ∧ n+z=x.due.amount ∧ m+z=x.funding.sent := by
  rw [reduction,← covered_iff]
  have enough (u : provision s x x.trigger.atTime=true) :
      given x.pact x.funding x.trigger.atTime=true ∧ matchClaim x.pact x.due=true := by
    simp only [provision,fits,funded,Bool.and_eq_true,beq_iff_eq] at u
    rw [u.2.1.1]
    exact ⟨u.1.1.1.1.1,u.2.2⟩
  apply and_congr_right
  intro h
  obtain ⟨a,b⟩ := enough h
  simp [covered,a,b,enables,Nat.ne_of_gt p,and_assoc]
  intros; exact eq_comm

theorem silent {s x t} (h : provision s x t=true) (a : x.instruction=none) (v) :
    balances s x .exercise v t=some (0,x.due.amount,x.funding.sent) := by
  simp [balances,applyTo,h,draw,covered,enables,a,Option.any,(Position.archived ..).1]

theorem earlier (s x r v t) (h : provision s x t=true)
    (a : t.earlier x.trigger.atTime=true) :
    balances s x r v t=some (0,x.due.amount,x.funding.sent) := by
  have b : x.trigger.atTime.through t=false := by
    rw [Bool.eq_false_iff,Ne,Moment.through_iff]
    rw [Moment.before_iff] at a; omega
  simp [balances,applyTo,h,draw,covered,occurs,b,(Position.archived ..).1]
end Dogma.Reserve.Prospect
