import Dogma.Domain



set_option autoImplicit false
namespace Dogma.EventKeys
variable {α β : Type}

def disjoint (xs : List (Item α)) (ys : List (Item β)) :=
  xs.all (fun x => ys.all (fun y => x.uid != y.uid))

theorem disjoint_iff (xs : List (Item α)) (ys : List (Item β)) :
    disjoint xs ys=true ↔ ∀ x ∈ xs, ∀ y ∈ ys, x.uid≠y.uid := by
  simp [disjoint,List.all_eq_true]

def distinct : List Key → Bool
  | [] => true
  | n::ns => ns.all (fun k => n != k) && distinct ns
inductive Unique : List Key → Prop
  | nil : Unique []
  | add {n ns} : n ∉ ns → Unique ns → Unique (n::ns)
theorem distinct_iff (ks) : distinct ks=true ↔ Unique ks := by
  induction ks with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons n ns ih =>
    have e : ns.all (fun k => n != k)=true ↔ n ∉ ns := by
      simp only [List.all_eq_true,bne_iff_ne]
      exact ⟨fun h m => h n m rfl,fun h j m eq => h (eq.symm ▸ m)⟩
    simp only [distinct,Bool.and_eq_true,e,ih]
    exact ⟨fun ⟨a,b⟩ => .add a b,fun h => by cases h; exact ⟨by assumption,by assumption⟩⟩

def opt (x : Option (Item α)) := (x.map Item.uid).toList
end Dogma.EventKeys
