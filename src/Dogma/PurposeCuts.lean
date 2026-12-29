import Dogma.WrittenIntent




set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace Dogma.Bilateral.Intent.Ties

abbrev Relation := Key → Key → Bool
abbrev Side := Key → Bool

def split (xs : List Key) (s : Side) :=
  xs.any s && xs.any (fun k => !(s k))

def crossing (xs : List Key) (v : Relation) (s : Side) :=
  xs.any fun i => xs.any fun j => (s i != s j) && v i j

def Cuts (xs : List Key) (s : Side) :=
  (∃ i ∈ xs, s i = true) ∧ ∃ j ∈ xs, s j = false

def Across (xs : List Key) (v : Relation) (s : Side) :=
  ∃ i ∈ xs, ∃ j ∈ xs, s i ≠ s j ∧ v i j = true

theorem split_iff (xs s) : split xs s = true ↔ Cuts xs s := by
  simp [split,Cuts,List.any_eq_true]

theorem crossing_iff (xs v s) : crossing xs v s = true ↔ Across xs v s := by
  simp [crossing,Across,List.any_eq_true,and_assoc]

def sides : List Key → List (List Key)
  | [] => [[]]
  | k::ks => let a := sides ks; a ++ a.map (List.cons k)

theorem includes (xs : List Key) (s : Side) : xs.filter s ∈ sides xs := by
  induction xs with
  | nil => exact List.mem_cons_self ..
  | cons x xs ih =>
    rw [sides,List.filter]
    cases s x
    · exact Joint.append.mpr (.inl ih)
    · exact Joint.append.mpr (.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))

def label (ls : List Key) : Side := fun x => decide (x ∈ ls)
theorem labels {xs : List Key} (s : Side) {x} (p : x ∈ xs) :
    label (xs.filter s) x = s x := by
  cases e : s x <;> simp [label,List.mem_filter,p,e]

inductive Reading where | each | whole
  deriving Repr, DecidableEq

def Covers (xs : List Key) (v : Relation) :=
  ∀ i ∈ xs, ∃ j ∈ xs, i ≠ j ∧ v i j = true

def Together (xs : List Key) (v : Relation) :=
  ∀ s, Cuts xs s → Across xs v s

def Meaning (xs : List Key) (v : Relation) : Reading → Prop
  | .each => Covers xs v
  | .whole => Together xs v

def holds (xs : List Key) (v : Relation) : Reading → Bool
  | .each => xs.all fun i => xs.any fun j => i != j && v i j
  | .whole => (sides xs).all fun ys =>
      !(split xs (label ys)) || crossing xs v (label ys)

theorem together_iff (xs v) : holds xs v .whole = true ↔ Together xs v := by
  simp only [holds,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true,crossing_iff]
  constructor
  · intro h s a
    have c : Cuts xs (label (xs.filter s)) := by
      obtain ⟨⟨i,p,u⟩,j,q,w⟩ := a
      exact ⟨⟨_,p,(labels s p).trans u⟩,_,q,(labels s q).trans w⟩
    rcases h _ (includes xs s) with n|⟨i,p,j,q,z,e⟩
    · rw [(split_iff _ _).mpr c] at n; contradiction
    · rw [labels s p,labels s q] at z
      exact ⟨_,p,_,q,z,e⟩
  · intro h ys _
    cases e : split xs (label ys)
    · exact .inl rfl
    · exact .inr (h _ ((split_iff _ _).mp e))

theorem holds_iff (xs v r) : holds xs v r = true ↔ Meaning xs v r := by
  cases r with
  | whole => exact together_iff _ _
  | each => simp [holds,Meaning,Covers,List.all_eq_true,List.any_eq_true,and_assoc]

def Below (xs : List Key) (u v : Relation) :=
  ∀ i ∈ xs, ∀ j ∈ xs, u i j = true → v i j = true

theorem expand {xs u v r} (h : Below xs u v) (m : Meaning xs u r) :
    Meaning xs v r := by
  cases r with
  | each =>
    intro i p
    obtain ⟨j,q,e,z⟩ := m i p
    exact ⟨j,q,e,h i p j q z⟩
  | whole =>
    intro s a
    obtain ⟨i,p,j,q,e,z⟩ := m s a
    exact ⟨_,p,_,q,e,h i p j q z⟩

theorem covers {xs v} (h : Together xs v) (symm : ∀ i j, v i j = v j i)
    (many : ∀ i ∈ xs, ∃ j ∈ xs, i ≠ j) : Covers xs v := by
  intro i p
  obtain ⟨j,q,neq⟩ := many i p
  let s := fun k => decide (i=k)
  have c : Cuts xs s := ⟨⟨_,p,by simp [s]⟩,_,q,by simp [s,neq]⟩
  obtain ⟨x,a,y,b,d,t⟩ := h _ c
  by_cases z : i = x
  · subst x
    exact ⟨y,b,fun w => d (congrArg s w),t⟩
  · by_cases w : i = y
    · subst y
      exact ⟨x,a,z,(symm x i).symm.trans t⟩
    · simp [s,z,w] at d
end Dogma.Bilateral.Intent.Ties
