import Dogma.TimeRule



set_option autoImplicit false
namespace Dogma.Advance
open Timing

def hit (b : Bond) (cut : Moment) (xs : List (Item Delivery)) (e : Item Delivery) :=
  b.direct e && e.time.through cut && decide (0 < b.units) &&
    decide (b.units ≤ volume b e.time xs)

def Reached (b : Bond) (cut : Moment) (xs : List (Item Delivery)) (e : Item Delivery) :=
  Qualifies b e ∧ e.time.through cut = true ∧ 0 < b.units ∧
    ∃ n, Received b e.time xs n ∧ b.units ≤ n

theorem hit_iff (b : Bond) (cut : Moment) (xs : List (Item Delivery)) (e : Item Delivery) :
    hit b cut xs e = true ↔ Reached b cut xs e := by
  simp [hit,Reached,← received_iff,direct_iff,and_assoc]

def threshold (b : Bond) (cut : Moment) (xs : List (Item Delivery)) :=
  Trace.initial (hit b cut xs) xs

def Trigger (b : Bond) (cut : Moment) (xs : List (Item Delivery)) (e : Item Delivery) :=
  Trace.Admissible xs ∧ e ∈ xs ∧ Reached b cut xs e ∧
    ∀ y ∈ xs, Reached b cut xs y → e.time.through y.time = true

theorem threshold_iff (b : Bond) (cut : Moment) (xs : List (Item Delivery)) (e : Item Delivery) :
    threshold b cut xs = some e ↔ Trigger b cut xs e := by
  simp only [threshold,Trace.initial_iff,Trace.First,Trigger,hit_iff]

theorem stable {b : Bond} {t u : Moment} {xs : List (Item Delivery)} {e : Item Delivery}
    (h : threshold b t xs = some e) (later : t.through u = true) :
    threshold b u xs = some e := by
  obtain ⟨ord,m,⟨a,i,n,g⟩,first⟩ := (threshold_iff _ _ _ _).mp h
  have v : e.time.through u = true := by
    simp only [Moment.through_iff] at *
    omega
  apply (threshold_iff _ _ _ _).mpr
  refine ⟨ord,m,⟨a,v,n,g⟩,?_⟩
  rintro y hy ⟨yq,_,yn,yg⟩
  by_cases w : y.time.through t = true
  · exact first y hy ⟨yq,w,yn,yg⟩
  · simp only [Moment.through_iff] at *
    omega

def waiting (b : Bond) (cut : Moment) (xs : List (Item Delivery)) (days : Nat) : Option Window :=
  if 0 < days then (threshold b cut xs).map (fun x => after x.time.day days)
  else none

theorem period_iff (b : Bond) (cut : Moment) (xs : List (Item Delivery)) (d : Nat) (w : Window) :
    waiting b cut xs d = some w ↔ 0 < d ∧ ∃ e, Trigger b cut xs e ∧
      w.start = e.time.day + 1 ∧ w.last = e.time.day + d := by
  by_cases h : 0 < d
  · cases w
    cases k : threshold b cut xs <;> simp [waiting,h,← threshold_iff,k,after] <;>
      exact ⟨fun ⟨a,b⟩ => ⟨a.symm,b.symm⟩,fun ⟨a,b⟩ => ⟨a.symm,b.symm⟩⟩
  · simp [waiting,h]


def nextDate (closed : List Nat) (start : Nat) : Nat → Option Nat
  | 0 => none
  | n+1 => if start ∈ closed then nextDate closed (start+1) n else some start

theorem open_iff (closed : List Nat) (start fuel d : Nat) :
    nextDate closed start fuel = some d ↔
    start ≤ d ∧ d < start + fuel ∧ d ∉ closed ∧ ∀ k, start ≤ k → k < d → k ∈ closed := by
  induction fuel generalizing start with
  | zero => simp [nextDate]; omega
  | succ n ih =>
    rw [nextDate]
    by_cases h : start ∈ closed
    · rw [if_pos h,ih]
      constructor
      · rintro ⟨a,b,c,k⟩
        refine ⟨by omega,by omega,c,?_⟩
        intro x i j
        by_cases u : start = x
        · exact u ▸ h
        · exact k x (by omega) j
      · rintro ⟨a,b,c,k⟩
        have l : start ≠ d := by intro e; exact c (e ▸ h)
        exact ⟨by omega,by omega,c,fun x i => k x (by omega)⟩
    · rw [if_neg h,Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨by omega,by omega,h,fun x a b => by omega⟩
      · rintro ⟨a,_,_,k⟩
        have u : ¬ start < d := fun v => h (k start (Nat.le_refl _) v)
        omega

def price : Bond := ⟨9,4,3,.agreement,20,10,.doAct,.money 1,10⟩
def paid (uid day pos n : Nat) : Item Delivery := ⟨uid,4,⟨day,pos⟩,⟨9,20,10,.money 1,n⟩⟩
def history (d n : Nat) := [paid 1 1 1 6,paid 2 d 2 n]
def legacy (cut d n : Nat) := do
  let w ← waiting price ⟨cut,9⟩ (history d n) 7
  nextDate [13,14] w.last 3

theorem tests :
    waiting price ⟨3,2⟩ (history 3 4) 5 = some ⟨4,8⟩ ∧
    waiting price ⟨3,1⟩ (history 3 4) 5 = none ∧
    waiting price ⟨3,2⟩ (history 3 3) 5 = none ∧
    waiting price ⟨3,2⟩ [{paid 1 3 0 10 with what:=⟨9,21,10,.money 1,10⟩}] 5 = none ∧
    threshold price ⟨3,2⟩ [paid 1 3 1 6,paid 2 3 2 4] = some (paid 2 3 2 4) ∧
    threshold price ⟨3,2⟩ [paid 1 3 1 6,paid 1 3 2 4] = none ∧
    threshold price ⟨4,0⟩ [paid 1 3 1 10,paid 2 3 2 4] = some (paid 1 3 1 10) ∧
    legacy 6 6 4 = some 15 ∧ legacy 5 5 4 = some 12 ∧
    legacy 6 6 3 = none ∧ nextDate [13,14] 13 2 = none := by decide
end Dogma.Advance
