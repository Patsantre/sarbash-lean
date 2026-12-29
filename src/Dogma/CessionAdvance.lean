import Dogma.CessionBan
set_option autoImplicit false

namespace Dogma.Cession


structure Approval where
  transfer : Move
  voter : Person
  date : Moment
  waivesCost : Bool := false
  deriving Repr, DecidableEq

def yes (m : Move) (voter : Person) (t : Moment) (sig : List Approval) :=
  sig.any (fun a => a.transfer == m && a.voter == voter && a.date.through t)

theorem yes_iff (m : Move) (p : Person) (t : Moment) (sig : List Approval) :
    yes m p t sig = true ↔ ∃ a, a ∈ sig ∧ a.transfer = m ∧ a.voter = p ∧ a.date.through t = true := by
  simp [yes,List.any_eq_true,and_assoc]

theorem continued (m : Move) (p : Person) (t k : Moment) (sig : List Approval)
    (h : t.through k = true) (v : yes m p t sig = true) : yes m p k sig = true := by
  obtain ⟨a,b,c,d,e⟩ := (yes_iff ..).mp v
  refine (yes_iff ..).mpr ⟨a,b,c,d,?_⟩
  simp only [Moment.through_iff] at *;omega

namespace Ban
def waived (m : Move) (sig : List Approval) :=
  sig.any fun a => a.transfer == m && a.voter == m.debtor && a.date.through m.date && a.waivesCost

def prior (m : Move) (unit : Key) (x : Item Delivery) :=
  x.deal == m.deal && x.what.forKey == m.id && x.what.recipient == m.debtor &&
  (x.what.giver == m.old || x.what.giver == m.next) && x.what.object == .money unit &&
  x.time.earlier m.date

def Advance (m : Move) (unit : Key) (x : Item Delivery) :=
  x.deal = m.deal ∧ x.what.forKey = m.id ∧ x.what.recipient = m.debtor ∧
    (x.what.giver = m.old ∨ x.what.giver = m.next) ∧ x.what.object = .money unit ∧
    x.time.earlier m.date = true

theorem advance_iff (m : Move) (unit : Key) (x : Item Delivery) :
    prior m unit x = true ↔ Advance m unit x := by simp [prior,Advance,and_assoc]

def covered (m : Move) (unit : Key) : List (Item Delivery) → Nat
  | [] => 0
  | x::xs => (if prior m unit x then x.what.units else 0)+covered m unit xs

inductive Amount (m : Move) (unit : Key) : List (Item Delivery) → Nat → Prop
  | nil : Amount m unit [] 0
  | add {x xs n} (g : Advance m unit x) (h : Amount m unit xs n) :
      Amount m unit (x::xs) (x.what.units+n)
  | skip {x xs n} (g : ¬Advance m unit x) (h : Amount m unit xs n) :
      Amount m unit (x::xs) n

theorem amount_iff (m : Move) (unit : Key) (xs : List (Item Delivery)) (n : Nat) :
    covered m unit xs = n ↔ Amount m unit xs n := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      by_cases g : Advance m unit x
      · simpa [covered,advance_iff,g] using Amount.add g ih
      · simpa [covered,advance_iff,g] using Amount.skip g ih
  · intro h
    induction h with
    | nil => rfl
    | add g _ ih => simp [covered,advance_iff,g,ih]
    | skip g _ ih => simp [covered,advance_iff,g,ih]

def shortfall (m : Move) (sig : List Approval) (unit due : Nat) (xs : List (Item Delivery)) :=
  if Trace.ordered xs then some (if waived m sig then 0 else due-covered m unit xs)
  else none

theorem short_iff (m : Move) (sig : List Approval) (unit due : Nat)
    (xs : List (Item Delivery)) (q : Nat) :
    shortfall m sig unit due xs = some q ↔ Trace.Admissible xs ∧
    ∃ n, Amount m unit xs n ∧ (if waived m sig then 0 else due-n) = q := by
  simp [shortfall,Trace.ordered_iff,←amount_iff]

theorem must (m : Move) (sig : List Approval) (unit due : Nat)
    (xs : List (Item Delivery)) :
    (∃ u, shortfall m sig unit due xs = some u ∧ 0 < u) ↔
    Trace.Admissible xs ∧ waived m sig = false ∧ covered m unit xs < due := by
  simp only [short_iff,←amount_iff]
  constructor
  · rintro ⟨_,⟨a,_,rfl,rfl⟩,h⟩
    split at h
    · omega
    · next f => exact ⟨a,by simpa using f,by omega⟩
  · rintro ⟨a,b,c⟩
    exact ⟨_,⟨a,_,rfl,rfl⟩,by rw [b];simp;omega⟩

end Ban
end Dogma.Cession
