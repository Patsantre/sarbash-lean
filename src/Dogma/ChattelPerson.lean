import Dogma.ChattelFirst
import Dogma.FirstSuit


set_option autoImplicit false
namespace Dogma.Redress.Chattel.PersonOrder
open Price.Queue.First (Reach roll)

def leader (xs : List Claim) : Option Person :=
  match xs with
  | [] => none
  | x::_ => if only xs x.debt.creditor then some x.debt.creditor else none

theorem same (xs p) : leader xs=some p ↔ only xs p=true := by
  cases xs with
  | nil => simp [leader,only,List.isEmpty]
  | cons a as =>
    constructor
    · simp only [leader]
      split
      · intro h
        cases h
        assumption
      · intro h; cases h
    · intro h
      have eq := ((sole ..).mp h).2 a (by simp)
      simp [leader,eq,h]

def first (r : Reach) (k : ProofState) (xs : List Claim) : Option (Person × Why) :=
  match leader (candidates xs) with
  | some p => some (p,.creation)
  | none => if k=.impossible then
      (leader (filedFirst (roll r xs))).map (fun p => (p,.suit)) else none

theorem arising (r k xs p) : first r k xs=some (p,.creation) ↔
    candidates xs≠[] ∧ ∀ x ∈ candidates xs, x.debt.creditor=p := by
  rw [← sole,← same]
  cases e : leader (candidates xs) <;> cases k <;>
    cases y : leader (filedFirst (roll r xs)) <;> simp [first,e,y]

theorem filing (r k xs p) : first r k xs=some (p,.suit) ↔
    (∀ q, only (candidates xs) q=false) ∧ k=.impossible ∧
    filedFirst (roll r xs)≠[] ∧ ∀ x ∈ filedFirst (roll r xs), x.debt.creditor=p := by
  have u : (∀ q, only (candidates xs) q=false) ↔ leader (candidates xs)=none := by
    simp only [← Bool.not_eq_true,←same]
    cases leader (candidates xs) <;> simp
  rw [u,←sole,←same]
  cases e : leader (candidates xs) <;> cases k <;>
    cases y : leader (filedFirst (roll r xs)) <;> simp [first,e,y]

theorem each (r k xs p) (w : first r k xs=some (p,.suit)) (x) (h : x ∈ filedFirst (roll r xs)) :
    x.debt.creditor=p ∧ ∃ t, x.filed=some t ∧ ∀ y ∈ roll r xs, ∀ u, y.filed=some u → t.through u=true :=
  ⟨((filing ..).mp w).2.2.2 x h,((suit ..).mp h).2⟩

theorem unique (r k xs p q a b) (h : first r k xs=some (p,a)) (e : first r k xs=some (q,b)) :
    p=q ∧ a=b := Prod.mk.inj (Option.some.inj (h.symm.trans e))



def exactClaim (r : Reach) (k : ProofState) (xs : List Claim) :=
  (Price.Queue.First.pick r k xs).filter fun y =>
    decide (first r k xs=some (y.1.debt.creditor,y.2))

theorem exact_iff (r k xs x w) : exactClaim r k xs=some (x,w) ↔
    Price.Queue.First.Selected r k xs x w ∧ first r k xs=some (x.debt.creditor,w) := by
  rw [←Price.Queue.First.decision]
  cases h : Price.Queue.First.pick r k xs with
  | none => simp [exactClaim,h,Option.filter]
  | some z =>
    obtain ⟨y,b⟩ := z
    simp [exactClaim,h,Option.filter]
    constructor
    · rintro ⟨a,rfl,rfl⟩; exact ⟨⟨rfl,rfl⟩,a⟩
    · rintro ⟨⟨rfl,rfl⟩,a⟩; exact ⟨a,rfl,rfl⟩
end Dogma.Redress.Chattel.PersonOrder
