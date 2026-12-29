import Dogma.PluralWorlds
import Dogma.PluralDemand


set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Plural.External.Schedule
open Active

def measuredAt {α : Type} [DecidableEq α] (x : History) (d k : Person)
    (f : Nat → View → Option α) :=
  (ticks x.c d k).bind fun n => read x (f n)

theorem measured_iff {α : Type} [DecidableEq α] (x d k)
    (f : Nat → View → Option α) (a) :
    measuredAt x d k f=some a ↔ ∃ n,ticks x.c d k=some n ∧ Valid x ∧
      ∀ z,World x z → f n z=some a := by
  simp only [measuredAt,Option.bind_eq_some,exactly]

def left (x : History) (d k : Person) (n : Nat) (z : View) :=
  n-value (picked z.chosen) (entries x d k)

def credited (x : History) (d k : Person) (f : Portion.Pick) (n : Nat) (z : View) :=
  Portion.amount f (picked z.chosen) n (entries x d k)

def balance (x : History) (d k : Person) :=
  measuredAt x d k fun n z => some (left x d k n z)
def watch (x : History) (d k : Person) (f : Portion.Pick) :=
  measuredAt x d k fun n z => some (credited x d k f n z)

theorem remaining (x d k a) : balance x d k=some a ↔
    ∃ n,ticks x.c d k=some n ∧ Valid x ∧
    ∀ z,World x z → n-value (picked z.chosen) (entries x d k)=a := by
  simp only [balance,measured_iff,left,Option.some.injEq]

theorem discharged (x d k) : balance x d k=some 0 ↔
    ∃ n,ticks x.c d k=some n ∧ Valid x ∧
    ∀ z,World x z → n≤value (picked z.chosen) (entries x d k) := by
  simp only [remaining,Nat.sub_eq_zero_iff_le]

theorem contribution (x d k f a) : watch x d k f=some a ↔
    ∃ n,ticks x.c d k=some n ∧ Valid x ∧
    ∀ z,World x z → Portion.amount f (picked z.chosen) n (entries x d k)=a := by
  simp only [watch,measured_iff,credited,Option.some.injEq]

theorem sameDebtors (x d j k f) (p : fromAll x.c=true)
    (a : about x.c d k=true) (b : about x.c j k=true) :
    balance x d k=balance x j k ∧ watch x d k f=watch x j k f := by
  simp only [balance,watch,measuredAt,left,credited,(payerSide _ _ _ _ p a b).1,
    (samePayers _ _ _ _ p a b).2,and_self]

theorem sameCreditors (x d k j f) (p : toAll x.c=true)
    (a : about x.c d k=true) (b : about x.c d j=true) :
    balance x d k=balance x d j ∧ watch x d k f=watch x d j f := by
  simp only [balance,watch,measuredAt,left,credited,(holderSide _ _ _ _ p a b).1,
    (sameHolders _ _ _ _ p a b).2,and_self]

theorem released (x d k j i) (g : balance x d k=some 0)
    (p : fromAll x.c=true) (h : toAll x.c=true) (a : about x.c d k=true)
    (b : about x.c j i=true) : balance x j i=some 0 := by
  have e : about x.c j k=true :=
    (endpoints ..).mpr ⟨((endpoints ..).mp b).1,((endpoints ..).mp a).2⟩
  rw [←(sameCreditors x j k i (Portion.payer d) h e b).1,
    ←(sameDebtors x d j k (Portion.payer d) p a e).1,g]

theorem conservation (f v n ws) :
    Portion.amount f v n ws+Portion.amount (fun w => !(f w)) v n ws+
      (n-value v ws)=n := by
  induction ws generalizing n with
  | nil => simp [Portion.amount,value]
  | cons w ws ih =>
    have s := ih (n-Portion.units v w)
    simp only [Portion.amount,value,Nat.sub_sub,Portion.units] at s ⊢
    cases b : f w <;> simp only [b,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false] <;>
      omega

theorem within (x d k f a n) (h : watch x d k f=some a) (t : ticks x.c d k=some n) :
    a≤n ∧ ∀ z,World x z → a+credited x d k (fun w => !(f w)) n z+left x d k n z=n := by
  obtain ⟨b,k,v,r⟩ := (contribution ..).mp h
  obtain rfl := Option.some.inj (k.symm.trans t)
  obtain ⟨z,m⟩ := present _ v
  constructor
  · rw [←r z m]
    exact (Portion.bound ..).1
  intro y e
  rw [←r y e]
  exact conservation ..
end Dogma.Plural.External.Schedule
