import Dogma.PaymentOrder



set_option autoImplicit false
namespace Dogma.Amount
open Components

def add (s x : Parts) : Parts :=
  ⟨s.costs+x.costs,s.charge+x.charge,s.capital+x.capital,s.late+x.late⟩

theorem add_rank (k : Order) (s x : Parts) :
    toRank k (add s x) = add (toRank k s) (toRank k x) := by
  cases k with
  | mk a b => cases a <;> cases b <;> rfl

theorem add_total (s x : Parts) : (add s x).total = s.total+x.total := by
  simp only [Parts.total,add]
  omega

theorem respects (s x y : Parts) (a : Within x s) (b : Within y (rest s x))
    (u : Priority s x) (v : Priority (rest s x) y) : Priority s (add x y) := by
  simp only [Within,rest,Priority,add] at *
  exact ⟨by omega,by omega,by omega⟩

theorem together (k : Order) (s : Parts) (p q : Nat) :
    applyPayment k s (p+q) = add (applyPayment k s p) (applyPayment k (remains k s p) q) := by
  rw [apply_iff]
  obtain ⟨a,m,u⟩ := (apply_iff k s p _).mp rfl
  obtain ⟨b,n,v⟩ := (apply_iff k (remains k s p) q _).mp rfl
  refine ⟨?_,?_,?_⟩
  · simp only [Within,add,remains,rest] at a b ⊢
    omega
  · rw [add_total,m,n,balance]
    omega
  · rw [add_rank]
    have bj := (withinRank k _ _).mpr b
    simp only [remains,rest_rank] at v bj
    exact respects _ _ _ ((withinRank k _ _).mpr a) bj u v

theorem sequential (k : Order) (s : Parts) (p q : Nat) :
    remains k (remains k s p) q = remains k s (p+q) := by
  unfold remains
  rw [together]
  simp only [add,rest,remains,Nat.sub_sub]

def series (k : Order) (s : Parts) : List Nat → Parts
  | [] => s
  | n::ns => series k (remains k s n) ns

theorem still (k : Order) (s : Parts) : remains k s 0 = s := by
  have g : applyPayment k s 0 = ⟨0,0,0,0⟩ := by
    have h := (capacity k s 0).2
    generalize applyPayment k s 0 = x at h ⊢
    cases x with
    | mk a b c d =>
      simp only [Parts.total] at h
      simp only [Parts.mk.injEq]
      omega
  rw [remains,g]
  simp [rest]

def sum : List Nat → Nat
  | [] => 0
  | n::ns => n+sum ns

theorem series_iff (k : Order) (s : Parts) (ns : List Nat) (z : Parts) :
    series k s ns = z ↔ remains k s (sum ns) = z := by
  induction ns generalizing s with
  | nil => simp [series,sum,still]
  | cons n ns ih => rw [series,ih,sequential,sum]

def accepted (b : Bond) (cut : Moment) (xs : List (Item Delivery)) :=
  (xs.filter fun e => e.time.through cut && b.direct e).map (·.what.units)

theorem tally (b : Bond) (cut : Moment) (xs : List (Item Delivery)) :
    sum (accepted b cut xs) = volume b cut xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [accepted,List.filter,List.map,volume,Bool.and_eq_true] at *
    cases e.time.through cut <;> cases b.direct e <;> simp [sum,ih]

def file (k : Order) (s : Parts) (b : Bond) (cut : Moment) (xs : List (Item Delivery)) :=
  if Trace.ordered xs && s.total == b.units && Foreign.money b.object &&
      b.debtor != b.creditor && b.conduct == .doAct then
    some (series k s (accepted b cut xs))
  else none

theorem file_iff (k : Order) (s : Parts) (b : Bond) (cut : Moment) (xs : List (Item Delivery))
    (z : Parts) :
    file k s b cut xs = some z ↔ Trace.Admissible xs ∧ s.total = b.units ∧
      (∃ a, b.object = .money a) ∧ b.debtor ≠ b.creditor ∧ b.conduct = .doAct ∧
      ∃ p x, Received b cut xs p ∧ Applied k s p x ∧ rest s x = z := by
  have q : series k s (accepted b cut xs) = z ↔
      ∃ p x, Received b cut xs p ∧ Applied k s p x ∧ rest s x = z := by
    simp only [series_iff,tally,← received_iff,← apply_iff,remains]
    exact ⟨fun h => ⟨_,_,rfl,rfl,h⟩,by rintro ⟨_,_,rfl,rfl,h⟩; exact h⟩
  unfold file
  rw [← Trace.ordered_iff,← Foreign.money_iff,← q]
  have guard (u : Bool) : (if u then some (series k s (accepted b cut xs)) else none)=some z ↔
      u=true ∧ series k s (accepted b cut xs)=z := by cases u <;> simp
  rw [guard]
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,and_assoc]

end Dogma.Amount
