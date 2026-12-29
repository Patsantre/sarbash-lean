import Dogma.PromiseScope
import Dogma.Performance
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Personal.Promise.Receipts



def History (f : File) (k : Key) (t : Moment) (xs : List (Item Delivery)) :=
  f.debt.conduct=.doAct ∧ f.debt.object=.money k ∧ f.debt.debtor≠f.debt.creditor ∧
    f.born.through t=true ∧ Trace.Admissible xs ∧
    ∀ p ∈ xs, Qualifies f.debt p ∧ f.born.through p.time=true ∧ p.time.through t=true

def matchesDebt (f : File) (k : Key) (t : Moment) (xs : List (Item Delivery)) :=
  f.debt.conduct==.doAct && f.debt.object==.money k && f.debt.debtor != f.debt.creditor &&
    f.born.through t && Trace.ordered xs &&
    xs.all fun p => f.debt.direct p && f.born.through p.time && p.time.through t

theorem check (f k t xs) : matchesDebt f k t xs=true ↔ History f k t xs := by
  simp [matchesDebt,History,Trace.ordered_iff,List.all_eq_true,direct_iff,and_assoc]

def remaining (f : File) (k : Key) (n : Nat) : DebtBalance :=
  ⟨f,f.debt,k,f.debt.units-n,.principal⟩

structure View where
  account : Account
  request : Option Suit
  deriving Repr, DecidableEq

def evaluate (c : Cover) (f : File) (k : Key) (t : Moment) (xs : List (Item Delivery)) :=
  if matchesDebt f k t xs then
    let y := balance f.debt t xs
    some (View.mk y (recover c ⟨f,f.debt,k,y.openAmount,.principal⟩ t))
  else none

theorem evaluate_iff (c f k t xs z) :
    evaluate c f k t xs=some z ↔ History f k t xs ∧
      ∃ n, Received f.debt t xs n ∧ Balances f.debt.units n z.account ∧
      z.request=recover c (remaining f k n) t := by
  unfold evaluate
  rw [←check]
  split
  · rename_i ok
    simp only [ok,true_and,Option.some.injEq,←received_iff,exists_eq_left',←settle_iff]
    cases z
    simp only [balance,settle,remaining,View.mk.injEq]
    exact and_congr Iff.rfl eq_comm
  rename_i bad;simp [bad]

theorem zero (f : Frame) (nil : f.unpaid=some 0) : demand .ordinary f=none := by
  by_cases h : eligible f=true <;> simp [demand,h,nil,amount]

theorem noDemand (c f k t xs z n) (ok : evaluate c f k t xs=some z)
    (paid : Received f.debt t xs n) (all : f.debt.units≤n) :
    z.account.openAmount=0 ∧ z.account.extra=n-f.debt.units ∧ z.request=none := by
  obtain ⟨_,m,p,b,r⟩ := (evaluate_iff ..).mp ok
  have u := ((received_iff ..).mpr p).symm.trans ((received_iff ..).mpr paid)
  subst m
  rw [←settle_iff] at b
  rw [←b,r]
  refine ⟨(exhausted_iff ..).mpr all,rfl,zero _ ?_⟩
  exact congrArg some (Nat.sub_eq_zero_of_le all)

theorem stillDue (c f k t xs z r) (ok : evaluate c f k t xs=some z) :
    z.request=some r ↔
    ∃ n, Received f.debt t xs n ∧ Within c (remaining f k n) t ∧
      n < f.debt.units ∧ 0<amount (prepare c (remaining f k n) t) (f.debt.units-n) ∧
      r=⟨c.guaranty.creditor,c.guaranty.surety,c.guaranty.id,f.debt.key,
        .money k,amount (prepare c (remaining f k n) t) (f.debt.units-n)⟩ := by
  obtain ⟨_,n,h,_,e⟩ := (evaluate_iff ..).mp ok
  simp only [←received_iff,(received_iff ..).mpr h,exists_eq_left',e,recover_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,b⟩
    refine ⟨?_,a,b⟩
    change 0<amount _ (f.debt.units-n) at a
    unfold amount at a
    omega
  intro h;exact h.2

end Dogma.Personal.Promise.Receipts
