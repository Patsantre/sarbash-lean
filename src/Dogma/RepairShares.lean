import Dogma.RepairBill




set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.Shares

abbrev Units := List Key
def once : Units → Units
  | [] => []
  | n::ns => if n∈ns then once ns else n::once ns

theorem member (x xs) : x∈once xs ↔ x∈xs := by
  induction xs with
  | nil => simp [once]
  | cons y ys ih =>
    by_cases k : y∈ys
    · simp [once,k,ih]
      exact fun e => e.symm ▸ k
    · simp [once,k,ih]

theorem unique (xs) : EventKeys.Unique (once xs) := by
  induction xs with
  | nil => exact .nil
  | cons y ys ih =>
    by_cases k : y∈ys
    · simpa [once,k] using ih
    · rw [once,if_neg k]
      exact .add (by simpa [member] using k) ih

theorem fixed (xs) (h : EventKeys.Unique xs) : once xs=xs := by
  induction h with
  | nil => rfl
  | add n _ ih => rw [once,if_neg n,ih]

theorem capped (xs) : (once xs).length≤xs.length := by
  induction xs with
  | nil => simp [once]
  | cons y ys ih => rw [once];split <;> simp only [List.length_cons] <;> omega

theorem amount (xs) : (once xs).length=xs.length ↔ EventKeys.Unique xs := by
  refine ⟨?_,fun m => congrArg List.length (fixed _ m)⟩
  induction xs with
  | nil => exact fun _ => .nil
  | cons y ys ih =>
    by_cases k : y∈ys
    · simp [once,k];have := capped ys; omega
    · simp [once,k];exact fun b => .add k (ih b)

structure Part where
  id : Key
  pieces : Units
  deriving Repr,DecidableEq

def all (xs : List Part) := xs.bind Part.pieces
def covered (xs : List Part) := once (all xs)
def total (xs : List Part) := (covered xs).length

theorem eligible (xs n) : n∈covered xs ↔ ∃ a∈xs,n∈a.pieces := by
  rw [covered,member,all,Dogma.Joint.collect]

theorem distinct (xs) : EventKeys.Unique (covered xs) := unique _

theorem exactTotal (xs) : total xs=(all xs).length ↔ EventKeys.Unique (all xs) := amount _

theorem add (a xs n) : n∈covered (a::xs) ↔ n∈a.pieces ∨ n∈covered xs := by
  rw [eligible,eligible]
  simp [or_and_right,exists_or]

theorem overlap (a b : Part) (h : ∃ n,n∈a.pieces ∧ n∈b.pieces) :
    total [a,b]<a.pieces.length+b.pieces.length := by
  have bad {ys : Units} (q : EventKeys.Unique ys) : ∀ u v : Units,
      ys=u++v → ∀ i∈u,i ∉ v := by
    induction q with
    | nil => intro u v;cases u <;> simp
    | @add k ks n _ ih =>
      intro u v
      cases u with
      | nil => simp
      | cons z zs =>
        simp only [List.cons_append,List.cons.injEq]
        rintro ⟨rfl,rfl⟩ i b d
        rcases List.mem_cons.mp b with rfl|c
        · exact n ((Dogma.Joint.append ..).mpr (.inr d))
        exact ih zs v rfl i c d
  have x : all [a,b]=a.pieces++b.pieces := by simp [all,List.bind]
  obtain ⟨i,j,r⟩ := h
  have y : total [a,b]≠(all [a,b]).length := fun t =>
    bad ((exactTotal ..).mp t) _ _ x i j r
  have z : total [a,b]≤(all [a,b]).length := capped _
  rw [x,List.length_append] at y z
  omega

end Dogma.Redress.Replacement.Repair.Shares
