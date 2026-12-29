import Dogma.CreditPool
set_option autoImplicit false
namespace Dogma.Rank.Order.Pool.Terms




variable {α σ : Type}
inductive Clause (σ : Type) where
  | atom (a : σ)
  | deny (p : Clause σ)
  | both (p q : Clause σ)
  | either (p q : Clause σ)
  deriving Repr, DecidableEq

def Accepts (r : σ → α → Prop) (x : α) : Clause σ → Prop
  | .atom a => r a x
  | .deny p => ¬Accepts r x p
  | .both p q => Accepts r x p ∧ Accepts r x q
  | .either p q => Accepts r x p ∨ Accepts r x q

def holds (r : σ → α → Bool) (x : α) : Clause σ → Bool
  | .atom a => r a x
  | .deny p => !holds r x p
  | .both p q => holds r x p && holds r x q
  | .either p q => holds r x p || holds r x q

def Compatible (space : α → Prop) (r : σ → α → Prop) (cs : List (Clause σ)) :=
  ∃ x, space x ∧ ∀ c ∈ cs, Accepts r x c

theorem refuse (space : α → Prop) (r : σ → α → Prop) (cs : List (Clause σ)) :
    ¬Compatible space r cs ↔ ∀ x, space x → ∃ c ∈ cs, ¬Accepts r x c := by
  constructor
  · intro no x w
    apply Classical.byContradiction
    intro bad
    exact no ⟨x,w,fun c m => Classical.byContradiction fun n => bad ⟨c,m,n⟩⟩
  rintro h ⟨x,w,j⟩
  obtain ⟨c,m,g⟩ := h x w
  exact g (j c m)

theorem fewer {space : α → Prop} {r : σ → α → Prop} {cs ds : List (Clause σ)}
    (h : Compatible space r cs) (sub : ∀ c ∈ ds, c ∈ cs) : Compatible space r ds := by
  obtain ⟨x,w,j⟩ := h
  exact ⟨x,w,fun c k => j c (sub c k)⟩

theorem join (space : α → Prop) (r : σ → α → Prop) (cs ds : List (Clause σ)) :
    Compatible space r (cs++ds) ↔
      ∃ x, space x ∧ (∀ c ∈ cs, Accepts r x c) ∧ (∀ c ∈ ds, Accepts r x c) := by
  simp only [Compatible]
  apply exists_congr; intro x
  apply and_congr_right; intro _
  exact ⟨fun k => ⟨fun c j => k c (Joint.append.mpr (Or.inl j)),
    fun c j => k c (Joint.append.mpr (Or.inr j))⟩,
    fun ⟨k,t⟩ c m => (Joint.append.mp m).elim (k c) (t c)⟩

theorem holds_iff {r : σ → α → Bool} {meaning : σ → α → Prop}
    (spec : ∀ a x, r a x=true ↔ meaning a x) (x) (c) :
    holds r x c=true ↔ Accepts meaning x c := by
  induction c <;> simp_all [holds,Accepts,←Bool.not_eq_true]

def choose (xs : List α) (r : σ → α → Bool) (cs : List (Clause σ)) :=
  xs.filter fun x => cs.all (holds r x)

theorem choose_iff {xs : List α} {r : σ → α → Bool} {meaning : σ → α → Prop}
    {space : α → Prop} (cover : ∀ x, x ∈ xs ↔ space x)
    (spec : ∀ a x, r a x=true ↔ meaning a x) (x) (cs) :
    x ∈ choose xs r cs ↔ space x ∧ ∀ c ∈ cs, Accepts meaning x c := by
  simp only [choose,List.mem_filter,cover,List.all_eq_true,holds_iff spec]

theorem compatible_iff {xs : List α} {r : σ → α → Bool} {meaning : σ → α → Prop}
    {space : α → Prop} (cover : ∀ x, x ∈ xs ↔ space x)
    (spec : ∀ a x, r a x=true ↔ meaning a x) (cs) :
    (choose xs r cs).isEmpty=false ↔ Compatible space meaning cs := by
  have pop (ys : List α) : ys.isEmpty=false ↔ ∃ y, y ∈ ys := by
    cases ys with
    | nil => simp [List.isEmpty]
    | cons y ys => simp [List.isEmpty]; exact ⟨y,by simp⟩
  simp only [pop,choose_iff cover spec,Compatible]

end Dogma.Rank.Order.Pool.Terms
