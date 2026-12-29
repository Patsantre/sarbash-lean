import Dogma.PriorityLaw
import Dogma.Distinct



set_option autoImplicit false
namespace Dogma.Secondary.Special.Assets

structure Entry where
  id : Key
  entity : Person
  unit : Key
  asOf : Moment
  value : Nat
  attachable : Evidence
  deriving Repr, DecidableEq

def charge (e : Entry) (b : Bool) := if b then e.value else 0

inductive Valued : List Entry → Nat → Prop
  | empty : Valued [] 0
  | add {e : Entry} {xs : List Entry} {b : Bool} {n : Nat}
      (rule : e.attachable.allows b=true) (rest : Valued xs n) :
      Valued (e::xs) (charge e b+n)

def takeIf (e : Entry) (upper : Bool) :=
  if upper then e.attachable.allows true else !(e.attachable.allows false)

def edge (upper : Bool) : List Entry → Nat
  | [] => 0
  | e::xs => charge e (takeIf e upper)+edge upper xs

def feasible (xs : List Entry) := xs.all (fun e => e.attachable != .conflict)
def inspect (xs : List Entry) :=
  if feasible xs then [edge false xs,edge true xs] else []

theorem actual (xs : List Entry) (ok : feasible xs=true) (b : Bool) :
    Valued xs (edge b xs) := by
  induction xs with
  | nil => exact .empty
  | cons e xs ih =>
    have k : e.attachable≠.conflict ∧ feasible xs=true := by simpa [feasible] using ok
    apply Valued.add _ (ih k.2)
    have g := k.1
    cases q : e.attachable <;> cases b <;> simp [takeIf,q,Evidence.allows] at g ⊢

theorem extremes {xs n} (h : Valued xs n) :
    feasible xs=true ∧ edge false xs≤n ∧ n≤edge true xs := by
  induction h with
  | empty => exact ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
  | @add e xs b n v _r ih =>
    have k : e.attachable≠.conflict ∧
        charge e (takeIf e false)≤charge e b ∧ charge e b≤charge e (takeIf e true) := by
      cases q : e.attachable <;> cases b <;> simp [takeIf,q,Evidence.allows,charge] at v ⊢
    exact ⟨by simpa [feasible,k.1] using ih.1,Nat.add_le_add k.2.1 ih.2.1,
      Nat.add_le_add k.2.2 ih.2.2⟩

theorem witness {xs n} (h : n∈inspect xs) : Valued xs n := by
  cases k : feasible xs <;> simp [inspect,k] at h
  rcases h with rfl|rfl
  · exact actual xs k false
  · exact actual xs k true

def shortage (met : Bool) (balance : Nat) (xs : List Entry) :=
  Evidence.conclude (inspect xs) (fun n => met && decide (n<balance))

theorem possible (met balance xs b) :
    (shortage met balance xs).allows b=true ↔
      ∃ n, Valued xs n ∧ (met && decide (n<balance))=b := by
  rw [shortage,Evidence.conclude_iff]
  constructor
  · rintro ⟨n,h,a⟩;exact ⟨n,witness h,a⟩
  rintro ⟨n,h,g⟩
  obtain ⟨k,l,u⟩ := extremes h
  cases b
  · refine ⟨edge true xs,by simp [inspect,k],?_⟩
    cases met <;> simp at g ⊢
    omega
  · refine ⟨edge false xs,by simp [inspect,k],?_⟩
    cases met <;> simp at g ⊢
    omega

theorem definite (met balance xs) :
    shortage met balance xs=.yes ↔
      (∃ n,Valued xs n) ∧ met=true ∧ ∀ n,Valued xs n → n<balance := by
  rw [shortage,Evidence.certain_iff]
  constructor
  · rintro ⟨⟨m,h⟩,k⟩
    refine ⟨⟨m,witness h⟩,by have u := k m h; simp at u; exact u.1,?_⟩
    intro n v
    obtain ⟨q,_,u⟩ := extremes v
    have g := k (edge true xs) (by simp [inspect,q])
    simp at g;omega
  rintro ⟨⟨n,h⟩,rfl,g⟩
  exact ⟨⟨edge false xs,by simp [inspect,(extremes h).1]⟩,fun m v => by simp [g m (witness v)]⟩

end Dogma.Secondary.Special.Assets
