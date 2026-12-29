import Dogma.IndemnityDueFirst
import Dogma.IndemnityPassTests

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 5400000
namespace Dogma.Indemnify.Title.Pass.Pact

theorem moved {c d es e b z} (h : run c d es e=some (b,some z)) :
    z.acquired.b.units=c.file.original.b.units ∧ z.prior.b.units=0 ∧
    z.acquired.b.creditor=provider c.file ∧ z.acquired.b.debtor=c.file.original.b.debtor ∧
    z.source=e.uid ∧ z.atDate=e.time ∧ b.contract.openAmount=0 := by
  obtain ⟨l,_,f,a,k,m,w⟩ := (run_iff ..).mp h
  have s := (crossed _ _ _ _ f).2
  have v := (received_iff ..).mpr l.2.2.1
  unfold received at s
  rw [v] at s
  have q := (amounts _ _ _ ((books_iff ..).mpr l)).2.1
  simp only [a,k,m,w,change,true_and,Nat.sub_self,q]
  omega

theorem monotone (b : Bond) (t : Moment) (xs ys : Payments) :
    volume b t xs ≤ volume b t (xs++ys) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    change volume b t (x::xs) ≤ volume b t (x::(xs++ys))
    simp only [volume]
    omega

theorem noSecond {c d es e b z} (h : run c d es e=some (b,some z)) (g ys p a s) :
    run c g ((es++[e])++ys) p≠some (a,some s) := by
  intro j
  obtain ⟨l,_,f,_⟩ := (run_iff ..).mp h
  obtain ⟨w,_,v,_⟩ := (run_iff ..).mp j
  have k := Option.some.inj (((duty_iff ..).mpr l.1).symm.trans ((duty_iff ..).mpr w.1))
  rw [←k] at v
  have r := (crossed _ _ _ _ f).2
  have q := (crossed _ _ _ _ v).1
  exact (Nat.not_lt_of_le (Nat.le_trans r (monotone _ _ _ ys))) q

theorem twoLimits (c es b) (h : books c es=some b) :
    (b.cover.openAmount=0 ∧ 0<b.contract.openAmount) ↔
    c.file.damage.gross ≤ b.received ∧ b.received < b.agreed := by
  have w := (books_iff ..).mp h
  have p := (settle_iff ..).mpr w.2.2.2.1
  have q := (settle_iff ..).mpr w.2.2.2.2
  rw [←p,←q]
  simp only [settle]
  omega

namespace Trials
open Pass.Tests (job damageDoc cash right showRight earlier fromActor ledger69 ledger70 ledger71)
def read (xs e) :=
  (Pact.run job damageDoc xs e).map fun t => (t.1,t.2.map showRight)

theorem stages :
    read [] (Pass.Tests.cash 69)=some (ledger69,none) ∧
    read [] (Pass.Tests.cash 70)=some (ledger70,none) ∧
    Pass.Tests.view job damageDoc .afterFull [] (Pass.Tests.cash 70)=some (ledger70,some (right 70 0)) ∧
    read [] (Pass.Tests.cash 71)=some (ledger71,some (right 70 0)) ∧
    read [earlier 70] (Pass.Tests.cash 1)=some (ledger71,some (right 70 0)) ∧
    read [earlier 69] (Pass.Tests.cash 2)=some (ledger71,some (right 70 0)) ∧
    read [Pass.Tests.cash 70] (Pass.Tests.cash 1)=none ∧
    read [earlier 71] (Pass.Tests.cash 1)=some (⟨71,72,⟨71,0,1⟩,⟨70,0,2⟩⟩,none) ∧
    read [fromActor] (Pass.Tests.cash 71)=some (ledger71,none) := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Indemnify.Title.Pass.Pact
