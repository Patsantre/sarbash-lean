import Dogma.CivilDays
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Dogma.Timing.Civil



def whole (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => whole i n + size (i+n)

theorem lower (i k) (pos : 0<k) : size i ≤ whole i k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp [whole]
    | succ k => rw [whole]; exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

theorem firstDay (i k) : walk ⟨i,1⟩ (whole i k)=⟨i+k,1⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [whole,walk_add,ih,turn]
    simp [Nat.add_assoc]

def goal (x : Day) (k : Nat) : Day := ⟨x.index+k,min x.number (size (x.index+k))⟩
def distance (x : Day) (k : Nat) :=
  whole x.index k + (goal x k).number - x.number

theorem legal (x k) (good : Valid x) : Valid (goal x k) := by
  have h := bounds (x.index+k)
  unfold Valid at good ⊢
  simp only [goal]
  omega

theorem positive (x k) (good : Valid x) (pos : 0<k) : 0<distance x k := by
  have step := lower x.index k pos
  have hit := legal x k good
  unfold Valid at *
  unfold distance
  omega

theorem fromStart (x : Day) (good : Valid x) :
    walk ⟨x.index,1⟩ (x.number-1)=x := by
  unfold Valid at good
  rw [within _ _ _ (by omega),show 1+(x.number-1)=x.number by omega]

theorem counted (x k) (good : Valid x) (pos : 0<k) : walk x (distance x k)=goal x k := by
  have step := lower x.index k pos
  have hit := legal x k good
  have sum : x.number-1+distance x k=whole x.index k+((goal x k).number-1) := by
    unfold Valid at *
    unfold distance
    omega
  calc
    _ = walk (walk ⟨x.index,1⟩ (x.number-1)) (distance x k) := by rw [fromStart x good]
    _ = walk ⟨x.index+k,1⟩ ((goal x k).number-1) := by rw [←walk_add,sum,walk_add,firstDay]
    _ = _ := fromStart _ hit

inductive ShortMonth where | last | unresolved
  deriving Repr, DecidableEq

def addMonths (v : ShortMonth) (x : Day) (k : Nat) :=
  if v=.last ∨ x.number≤size (x.index+k) then some (distance x k) else none

def EndDate (v : ShortMonth) (x : Day) (k : Nat) (y : Day) :=
  Valid y ∧ y.index=x.index+k ∧ (y.number=x.number ∨
    v=.last ∧ y.number=size y.index ∧ y.number<x.number)

theorem month_iff (v x k n) (good : Valid x) (pos : 0<k) :
    addMonths v x k=some n ↔ EndDate v x k (walk x n) := by
  have valid := legal x k good
  constructor
  · intro h
    unfold addMonths at h
    split at h
    · rename_i okay
      cases Option.some.inj h
      rw [counted _ _ good pos]
      refine ⟨valid,rfl,?_⟩
      by_cases small : x.number≤size (x.index+k)
      · exact Or.inl (Nat.min_eq_left small)
      exact Or.inr ⟨okay.resolve_right small,Nat.min_eq_right (by omega),by simp only [goal]; omega⟩
    contradiction
  rintro ⟨ok,idx,same⟩
  have sizeOf : (walk x n).number≤size (x.index+k) := by rw [←idx];exact ok.2.2
  have permit : v=.last ∨ x.number≤size (x.index+k) := by
    rcases same with h|h
    · exact Or.inr (h ▸ sizeOf)
    exact Or.inl h.1
  have day : (walk x n).number=(goal x k).number := by
    simp only [goal]
    rcases same with h|⟨_,h,lt⟩
    · omega
    rw [idx] at h
    omega
  have eq : walk x n=goal x k := by
    have equal (a b : Day) (i : a.index=b.index) (d : a.number=b.number) : a=b := by
      cases a; cases b; simp_all
    exact equal _ _ idx day
  have only := (sameDay x n (distance x k)).mp (eq.trans (counted _ _ good pos).symm)
  simp only [addMonths,if_pos permit,only]

theorem short_iff (v x k) : addMonths v x k=none ↔
    v=.unresolved ∧ size (x.index+k)<x.number := by
  cases v <;> simp [addMonths]

end Dogma.Timing.Civil
