import Dogma.Domain




set_option autoImplicit false
namespace Dogma

structure Delivery where
  forKey : Key
  giver : Person
  recipient : Person
  object : Object
  units : Nat
  deriving Repr, DecidableEq

def Bond.direct (b : Bond) (e : Item Delivery) : Bool :=
  b.conduct == .doAct && e.deal == b.deal && e.what.forKey == b.key &&
  e.what.giver == b.debtor && e.what.recipient == b.creditor && e.what.object == b.object &&
  decide (0 < e.what.units)

def Qualifies (b : Bond) (e : Item Delivery) : Prop :=
  e.deal = b.deal ∧ e.what.forKey = b.key ∧
  Owes b e.what.giver e.what.recipient .doAct e.what.object b.units ∧ 0 < e.what.units

theorem direct_iff (b : Bond) (e : Item Delivery) : b.direct e = true ↔ Qualifies b e := by
  simp [Bond.direct,Qualifies,Owes,and_assoc]
  constructor
  · rintro ⟨m,k,t,g,r,o,n⟩
    exact ⟨k,t,g.symm,r.symm,m,o.symm,n⟩
  · rintro ⟨k,t,g,r,m,o,n⟩
    exact ⟨m,k,t,g.symm,r.symm,o.symm,n⟩

theorem wrong_recipient (b : Bond) (e : Item Delivery)
    (h : e.what.recipient ≠ b.creditor) : b.direct e = false := by
  simp [Bond.direct,h]



def volume (b : Bond) (t : Moment) : List (Item Delivery) → Nat
  | [] => 0
  | e :: es =>
    (if e.time.through t = true ∧ b.direct e = true then e.what.units else 0) + volume b t es


inductive Received (b : Bond) (t : Moment) : List (Item Delivery) → Nat → Prop
  | start : Received b t [] 0
  | includeEvent {e : Item Delivery} {es n} (h : Received b t es n)
      (time : e.time.through t = true) (proper : Qualifies b e) :
      Received b t (e :: es) (e.what.units + n)
  | omitEvent {e : Item Delivery} {es n} (h : Received b t es n)
      (external : ¬ (e.time.through t = true ∧ Qualifies b e)) :
      Received b t (e :: es) n

theorem received_iff (b : Bond) (t : Moment) (es : List (Item Delivery)) (n : Nat) :
    volume b t es = n ↔ Received b t es n := by
  constructor
  · rintro rfl
    induction es with
    | nil => exact .start
    | cons e es ih =>
      simp only [volume]
      split
      · next h => exact .includeEvent ih h.1 ((direct_iff _ _).mp h.2)
      · next h => rw [Nat.zero_add]; exact .omitEvent ih (by rwa [← direct_iff])
  · intro h
    induction h with
    | start => rfl
    | includeEvent _ h g ih => simp [volume,h,direct_iff,g,ih]
    | omitEvent _ h ih =>
      rw [← direct_iff] at h
      rw [volume,if_neg h,ih,Nat.zero_add]

structure Account where
  credited : Nat
  openAmount : Nat
  extra : Nat
  deriving Repr, DecidableEq

def settle (face paid : Nat) : Account :=
  ⟨min face paid,face-paid,paid-face⟩

def Balances (face paid : Nat) (a : Account) : Prop :=
  a.credited + a.openAmount = face ∧ a.credited + a.extra = paid ∧
  (a.openAmount = 0 ∨ a.extra = 0)

theorem settle_iff (face paid : Nat) (a : Account) :
    settle face paid = a ↔ Balances face paid a := by
  cases a; simp [settle,Balances]; omega

theorem exhausted_iff (face paid : Nat) :
    (settle face paid).openAmount = 0 ↔ face ≤ paid := by
  simp [settle]; omega

def balance (b : Bond) (t : Moment) (es : List (Item Delivery)) : Account :=
  settle b.units (volume b t es)

theorem balance_iff (b : Bond) (t : Moment) (es : List (Item Delivery)) (a : Account) :
    balance b t es = a ↔ ∃ n, Received b t es n ∧ Balances b.units n a := by
  simp only [balance,settle_iff,← received_iff]
  exact ⟨fun h => ⟨_,rfl,h⟩,fun ⟨_,k,g⟩ => k.symm ▸ g⟩

theorem cut_monotone (b : Bond) (es : List (Item Delivery))
    (left right : Moment) (h : left.through right = true) :
    volume b left es ≤ volume b right es := by
  induction es with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
    have earlier : e.time.through left = true → e.time.through right = true := by
      simp only [Moment.through_iff] at *
      omega
    simp only [volume,Bool.and_eq_true]
    split <;> split <;> first | omega | simp_all

theorem decreasing (b : Bond) (es : List (Item Delivery))
    (left right : Moment) (h : left.through right = true) :
    (balance b right es).openAmount ≤ (balance b left es).openAmount := by
  have le := cut_monotone b es left right h
  simp only [balance,settle]
  omega


theorem consume_twice (n x y : Nat) :
    (settle (settle n x).openAmount y).openAmount = (settle n (x+y)).openAmount ∧
    (settle n x).credited + (settle (settle n x).openAmount y).credited =
      (settle n (x+y)).credited := by
  simp only [settle]
  omega

namespace PerformanceExamples
def price : Bond := ⟨8,7,1,.agreement,20,10,.doAct,.money 1,5⟩
def transfer (target n : Nat) : Item Delivery :=
  ⟨2,7,⟨3,1⟩,⟨8,20,target,.money 1,n⟩⟩

theorem control :
    balance price ⟨3,1⟩ [transfer 10 2] = ⟨2,3,0⟩ ∧
    balance price ⟨3,1⟩ [transfer 10 5] = ⟨5,0,0⟩ ∧
    balance price ⟨3,1⟩ [transfer 10 6] = ⟨5,0,1⟩ ∧
    balance price ⟨3,1⟩ [transfer 11 5] = ⟨0,5,0⟩ ∧
    balance price ⟨3,0⟩ [transfer 10 5] = ⟨0,5,0⟩ ∧
    balance price ⟨3,1⟩ [{transfer 10 5 with deal := 9}] = ⟨0,5,0⟩ ∧
    price.matches ⟨10,20,.doAct,.money 1,5⟩ = true ∧
    price.matches ⟨20,10,.doAct,.money 1,5⟩ = false := by decide
end PerformanceExamples
end Dogma
