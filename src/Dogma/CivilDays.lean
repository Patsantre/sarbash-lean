import Dogma.Advance
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Timing.Civil




structure Day where
  index : Nat
  number : Nat
  deriving Repr, DecidableEq

def leap (y : Nat) := decide (y%400=0 ∨ (y%4=0 ∧ y%100≠0))
def size (i : Nat) :=
  if i%12=1 then (if leap (i/12) then 29 else 28)
  else if i%12=3 ∨ i%12=5 ∨ i%12=8 ∨ i%12=10 then 30 else 31

theorem bounds (i) : 28 ≤ size i ∧ size i ≤ 31 := by
  unfold size; repeat' first | split | omega

def Valid (x : Day) := 12 ≤ x.index ∧ 1 ≤ x.number ∧ x.number ≤ size x.index
def usable (x : Day) := decide (12 ≤ x.index ∧ 1 ≤ x.number ∧ x.number ≤ size x.index)
theorem usable_iff (x) : usable x=true ↔ Valid x := by simp [usable,Valid]

def date (y m d : Nat) :=
  let x : Day := ⟨12*y+(m-1),d⟩
  if 1≤m ∧ m≤12 ∧ usable x then some x else none

theorem date_iff (y m d x) : date y m d=some x ↔
    1≤m ∧ m≤12 ∧ Valid x ∧ x.index/12=y ∧ x.index%12+1=m ∧ x.number=d := by
  unfold date
  dsimp only
  split
  · rename_i h
    obtain ⟨lo,hi,ok⟩ := h
    rw [usable_iff] at ok
    constructor
    · rintro e
      cases Option.some.inj e
      exact ⟨lo,hi,ok,by dsimp; omega,by dsimp; omega,rfl⟩
    rintro ⟨_,_,_,yr,mo,day⟩
    cases x; simp only at yr mo day ⊢
    congr 2 <;> omega
  rename_i bad
  constructor
  · intro h; contradiction
  rintro ⟨lo,hi,ok,yr,mo,day⟩
  have eq : (⟨12*y+(m-1),d⟩ : Day)=x := by
    cases x; simp only at yr mo day ⊢
    congr <;> omega
  exact (bad ⟨lo,hi,eq.symm ▸ (usable_iff ..).mpr ok⟩).elim

def next (x : Day) : Day :=
  if x.number<size x.index then ⟨x.index,x.number+1⟩ else ⟨x.index+1,1⟩
def walk (x : Day) : Nat → Day
  | 0 => x
  | n+1 => next (walk x n)

theorem nextValid (x) (h : Valid x) : Valid (next x) := by
  have limit := bounds (x.index+1)
  unfold Valid at *
  unfold next
  split <;> dsimp <;> omega

theorem walkValid (x) (h : Valid x) (n) : Valid (walk x n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact nextValid _ ih

theorem walk_add (x m n) : walk x (m+n)=walk (walk x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg next ih

def Earlier (x y : Day) :=
  x.index<y.index ∨ (x.index=y.index ∧ x.number<y.number)

theorem rises (x n) (h : 0<n) : Earlier x (walk x n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    have rise : Earlier (walk x n) (walk x (n+1)) := by
      rw [walk]
      unfold Earlier next; split <;> dsimp <;> omega
    cases n with
    | zero => exact rise
    | succ n =>
      have r := ih (Nat.zero_lt_succ n)
      unfold Earlier at *; omega

theorem sameDay (x a b) : walk x a=walk x b ↔ a=b := by
  have ne (u v) (lt : u<v) : walk x u≠walk x v := by
    have h := rises (walk x u) (v-u) (by omega)
    rw [←walk_add,show u+(v-u)=v by omega] at h
    intro eq; rw [eq] at h
    unfold Earlier at h; omega
  refine ⟨fun h => ?_,congrArg (walk x)⟩
  rcases Nat.lt_trichotomy a b with lt | eq | gt
  · exact (ne a b lt h).elim
  · exact eq
  exact (ne b a gt h.symm).elim

theorem within (i d n : Nat) (small : d+n≤size i) :
    walk ⟨i,d⟩ n=⟨i,d+n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [walk,ih (by omega)]
    simp [next,show d+n<size i by omega,Nat.add_assoc]

theorem turn (i) : walk ⟨i,1⟩ (size i)=⟨i+1,1⟩ := by
  have lim := bounds i
  have eq : walk ⟨i,1⟩ (size i-1)=⟨i,size i⟩ := by
    rw [within _ _ _ (by omega),show 1+(size i-1)=size i by omega]
  calc
    _ = walk ⟨i,1⟩ ((size i-1)+1) := by rw [show size i-1+1=size i by omega]
    _ = _ := by rw [walk,eq]; simp [next]

end Dogma.Timing.Civil
