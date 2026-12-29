import Dogma.SlotPartsAnswer


set_option autoImplicit false
namespace Dogma.Fulfilment.Slots.Parts.Places

structure Leg where
  slot : Slot
  place : Option Nat

def FitsPlace (r : Leg) (x : Piece) := ∀ a, r.place=some a → x.event.place=a

def here (r : Leg) (x : Piece) : Bool :=
  match r.place with
  | some a => x.event.place == a
  | none => true

theorem here_iff (r x) : here r x=true ↔ FitsPlace r x := by
  cases r with | mk s a => cases a <;> simp [here,FitsPlace]

def remaining (r : Leg) (x : Piece) : Leg :=
  ⟨{r.slot with units:=r.slot.units-amount x},r.place⟩

def tail (r : Leg) (rs : List Leg) (x : Piece) :=
  if amount x=r.slot.units then rs else (remaining r x)::rs

def visit : List Leg → List Piece → Bool
  | [],[] => true
  | r::rs,x::xs => decide (amount x ≤ r.slot.units) && here r x && visit (tail r rs x) xs
  | _,_ => false

inductive Routed : List Leg → List Piece → Prop where
  | done : Routed [] []
  | finish {r rs x xs} : amount x=r.slot.units → FitsPlace r x →
      Routed rs xs → Routed (r::rs) (x::xs)
  | part {r rs x xs} : amount x<r.slot.units → FitsPlace r x →
      Routed (remaining r x::rs) xs → Routed (r::rs) (x::xs)

theorem visit_iff (rs xs) : visit rs xs=true ↔ Routed rs xs := by
  constructor
  · induction xs generalizing rs with
    | nil => cases rs with
      | nil => exact fun _ => .done
      | cons => simp [visit]
    | cons x xs ih =>
      cases rs with
      | nil => simp [visit]
      | cons r rs =>
        simp only [visit,Bool.and_eq_true,decide_eq_true_eq,here_iff]
        rintro ⟨⟨le,w⟩,a⟩
        by_cases k : amount x=r.slot.units
        · rw [tail,if_pos k] at a
          exact .finish k w (ih _ a)
        · rw [tail,if_neg k] at a
          exact .part (Nat.lt_of_le_of_ne le k) w (ih _ a)
  · intro h
    induction h with
    | done => rfl
    | finish a g _ ih =>
      simp only [visit,tail,if_pos a,decide_eq_true_eq,here_iff,Bool.and_eq_true]
      exact ⟨⟨Nat.le_of_eq a,g⟩,ih⟩
    | part a g _ ih =>
      simp only [visit,tail,if_neg (Nat.ne_of_lt a),decide_eq_true_eq,here_iff,Bool.and_eq_true]
      exact ⟨⟨Nat.le_of_lt a,g⟩,ih⟩

theorem nextPlace {r rs x xs} (h : Routed (r::rs) (x::xs)) :
    FitsPlace r x ∧ Routed (tail r rs x) xs ∧
      (amount x < r.slot.units → ∀ y ys, xs=y::ys → FitsPlace r y) := by
  have a := (visit_iff ..).mpr h
  simp only [visit,Bool.and_eq_true,here_iff] at a
  refine ⟨a.1.2,(visit_iff ..).mp a.2,?_⟩
  intro less y ys w
  rw [w,tail,if_neg (Nat.ne_of_lt less),visit] at a
  exact (here_iff ..).mp ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp a.2).1).2

def blank (s : Slot) : Leg := ⟨s,none⟩

theorem noExtra {v o t ds ss xs} (h : Assigned v o t ds ss xs) :
    Routed (ss.map blank) xs := by
  induction h with
  | done => exact .done
  | finish a _ _ ih => exact .finish a (fun _ u => nomatch u) ih
  | part a _ _ ih => exact .part a (fun _ u => nomatch u) ih

end Dogma.Fulfilment.Slots.Parts.Places
