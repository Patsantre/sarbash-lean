import Dogma.GuaranteeHarm




set_option autoImplicit false
namespace Dogma.Guarantee.Harm
structure Observation where
  reimbursement : Nat
  actual : Nat
  deriving Repr, DecidableEq
def admissible (f : Nat → Nat) := ∀ u v, f u ≤ f v + (u-v)
def realizes (xs : List Observation) (f : Nat → Nat) := ∀ x ∈ xs, f x.reimbursement=x.actual
def plausible (xs : List Observation) := xs.all fun u => xs.all fun v =>
  decide (u.actual≤v.actual+(u.reimbursement-v.reimbursement))
def high : List Observation → Nat → Nat → Nat
  | [],_,cap => cap
  | x::xs,n,cap => min (x.actual+(n-x.reimbursement)) (high xs n cap)
def low : List Observation → Nat → Nat
  | [],_ => 0
  | x::xs,n => max (x.actual-(x.reimbursement-n)) (low xs n)
theorem high_iff (xs n k b) : b ≤ high xs n k ↔ b ≤ k ∧
    ∀ x ∈ xs, b≤x.actual+(n-x.reimbursement) := by
  induction xs with
  | nil => simp [high]
  | cons x xs ih => simp [high,Nat.le_min,ih,and_left_comm]
theorem low_iff (xs n b) : low xs n ≤ b ↔
    ∀ x ∈ xs, x.actual≤b+(x.reimbursement-n) := by
  induction xs with
  | nil => simp [low]
  | cons x xs ih =>
    simp only [low,Nat.max_le,ih,List.mem_cons]
    constructor
    · rintro ⟨h,t⟩ y (e|m)
      · subst y; omega
      · exact t y m
    · intro h
      have u := h _ (.inl rfl)
      exact ⟨by omega,fun y m => h _ (.inr m)⟩

theorem slope (xs k) : admissible (fun n => high xs n k) := by
  intro u v
  induction xs with
  | nil => exact Nat.le_add_right _ _
  | cons x xs ih =>
    simp only [high] at *
    omega

def geometric (xs : List Observation) (k : Nat) :=
  plausible xs && xs.all fun x => decide (x.actual≤k)
theorem exists_unanchored (xs k) : geometric xs k=true ↔
    ∃ f, admissible f ∧ realizes xs f ∧ ∀ n, f n≤k := by
  simp only [geometric,plausible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,c⟩
    refine ⟨fun n => high xs n k,slope xs k,?_,fun n => ((high_iff xs n k _).mp (Nat.le_refl _)).1⟩
    intro x hx
    apply Nat.le_antisymm
    · have t := ((high_iff xs x.reimbursement k _).mp (Nat.le_refl _)).2 _ hx
      simpa using t
    · exact (high_iff _ _ _ _).mpr ⟨c x hx,h x hx⟩
  · rintro ⟨f,g,h,b⟩
    exact ⟨fun u hu v hv => by rw [← h u hu,← h v hv]; exact g _ _,
      fun x hx => by rw [← h x hx]; exact b _⟩

theorem interpolation (xs n k b) : geometric xs k=true ∧ low xs n≤b ∧ b≤high xs n k ↔
    ∃ f, admissible f ∧ realizes xs f ∧ (∀ i, f i≤k) ∧ f n=b := by
  have h : geometric (⟨n,b⟩::xs) k=true ↔ geometric xs k=true ∧ low xs n≤b ∧ b≤high xs n k := by
    simp only [geometric,plausible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,low_iff,high_iff]
    constructor
    · rintro ⟨a,c⟩
      exact ⟨⟨fun x hx y hy => a x (.tail _ hx) y (.tail _ hy),fun x hx => c x (.tail _ hx)⟩,
        fun x hx => a x (.tail _ hx) _ (.head _),c _ (.head _),fun y hy => a _ (.head _) y (.tail _ hy)⟩
    · rintro ⟨⟨a,c⟩,l,m,u⟩
      constructor
      · intro x hx y hy
        cases hx <;> cases hy
        · simp
        · exact u _ (by assumption)
        · exact l _ (by assumption)
        · exact a _ (by assumption) _ (by assumption)
      · intro x hx
        cases hx
        · exact m
        · exact c _ (by assumption)
  rw [← h,exists_unanchored]
  simp [realizes,and_comm,and_left_comm,and_assoc]



def fixedOrigin (xs : List Observation) := (Observation.mk 0 0)::xs
def consistent (xs : List Observation) (k : Nat) := geometric (fixedOrigin xs) k
theorem origin (xs f) : realizes (fixedOrigin xs) f ↔ f 0=0 ∧ realizes xs f := by
  simp [realizes,fixedOrigin]
theorem exists_path (xs k) : consistent xs k=true ↔
    ∃ f, admissible f ∧ f 0=0 ∧ realizes xs f ∧ ∀ n, f n≤k := by
  simp only [consistent,exists_unanchored,origin,and_assoc]
theorem earned (f) (a : admissible f) (e : f 0=0) (n) : f n≤n := by
  simpa [e] using a n 0
theorem interval (xs n k b) : consistent xs k=true ∧ low xs n≤b ∧ b≤min n (high xs n k) ↔
    ∃ f, admissible f ∧ f 0=0 ∧ realizes xs f ∧ (∀ i, f i≤k) ∧ f n=b := by
  have h := interpolation (fixedOrigin xs) n k b
  simp only [origin,and_assoc] at h
  rw [← h]
  simp [consistent,fixedOrigin,low,high]

def complete (xs : List Observation) (paid damage cut b : Nat) :=
  let ys := ⟨paid,damage⟩::xs
  decide (cut≤paid) && xs.all (fun x => decide (x.reimbursement≤paid)) &&
    consistent ys damage && decide (low ys cut≤b) && decide (b≤min cut (high ys cut damage))
theorem complete_iff (xs paid damage n b) : complete xs paid damage n b=true ↔
    n≤paid ∧ (∀ x ∈ xs, x.reimbursement≤paid) ∧
    ∃ f, admissible f ∧ f 0=0 ∧ f paid=damage ∧ realizes xs f ∧
      (∀ i, f i≤damage) ∧ f n=b := by
  simp only [complete,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,and_assoc,interval]
  simp [realizes,and_assoc]
theorem transferable (xs p k n b) (h : complete xs p k n b=true) :
    b≤n ∧ b≤k ∧ n-b≤p-k ∧ k-b≤p-n := by
  obtain ⟨u,_,f,a,e,d,_,c,r⟩ := (complete_iff ..).mp h
  have x := earned f a e n
  have y := c n
  have z := a p n
  omega
theorem boundary :
    consistent [⟨0,30⟩] 60=false ∧ consistent [⟨29,30⟩] 60=false ∧
    consistent [⟨30,30⟩] 60=true ∧ complete [] 100 60 70 29=false ∧
    complete [] 100 60 70 30=true ∧ complete [] 100 60 70 60=true ∧
    complete [] 100 60 70 61=false ∧ complete [] 100 60 101 60=false ∧
    complete [⟨40,30⟩] 100 60 50 41=false ∧ complete [⟨40,30⟩] 100 60 50 40=true := by
  repeat' first | apply And.intro | rfl

def prior (again loss probe : Nat) :=
  let xs := [Observation.mk 0 0,⟨40,30⟩,⟨again,loss⟩,⟨130,60⟩]
  if consistent xs 60 then
    let a := low xs probe
    let b := high xs probe 60
    [1,a,b,60-b,60-a]
  else [0,0,0,0,0]
theorem beyond : prior 50 30 60=[1,30,40,20,30] ∧ prior 50 45 60=[0,0,0,0,0] ∧
    prior 60 40 60=[1,40,40,20,20] := by
  repeat' first | apply And.intro | rfl
end Dogma.Guarantee.Harm
