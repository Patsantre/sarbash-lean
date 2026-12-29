import Dogma.SeparateActsLedger
set_option autoImplicit false

namespace Dogma.Secondary.Means.Instant.SeparateActs
open Offset Several



def Within (c : Clause) (already k n : Nat) : Prop :=
  match c with
  | .each => True
  | .single => k ≤ if already = 0 then 1 else 0
  | .aggregate top => n ≤ top - already

def allowance (c : Clause) (already pair one : Nat) :=
  let all := if one = 0 then 0 else pair
  match c with
  | .each => all
  | .single => if already = 0 then one else 0
  | .aggregate top => min all (top-already)

theorem another_iff (c : Clause) (already pair one : Nat)
    (prior : 0 < already) (le : one ≤ pair) :
    0 < allowance c already pair one ↔
      0 < one ∧ (c = .each ∨ ∃ top, c = .aggregate top ∧ already < top) := by
  cases c <;> simp [allowance] <;> repeat' first | omega | split

theorem finiteSum (one n : Nat) :
    (∃ k, n ≤ k * one) ↔ one ≠ 0 ∨ n = 0 := by
  constructor
  · rintro ⟨k,h⟩
    by_cases z : one = 0
    · right; simpa [z] using h
    · exact .inl z
  · rintro (h|rfl)
    · exact ⟨n,by simpa using Nat.mul_le_mul_left n (show 1 ≤ one by omega)⟩
    · exact ⟨0,Nat.zero_le _⟩

theorem allowance_iff (c : Clause) (already pair one n : Nat) (le : one ≤ pair) :
    n ≤ allowance c already pair one ↔
      n ≤ pair ∧ ∃ k, Within c already k n ∧ n ≤ k * one := by
  cases c with
  | each =>
    simp only [allowance,Within,true_and,finiteSum]
    split <;> omega
  | aggregate top =>
    simp only [allowance,Within,exists_and_left,finiteSum]
    split <;> omega
  | single =>
    simp only [allowance,Within]
    split
    · constructor
      · intro h; exact ⟨Nat.le_trans h le,1,Nat.le_refl _,by simpa⟩
      · rintro ⟨_,k,h,l⟩
        exact Nat.le_trans l (by simpa using Nat.mul_le_mul_right one h)
    · constructor
      · intro h; exact ⟨by omega,0,Nat.le_refl _,by simpa using h⟩
      · rintro ⟨_,k,h,l⟩
        rw [Nat.eq_zero_of_le_zero h,Nat.zero_mul] at l
        exact l



def start (d : Facts) (s : Register.Ledger) (p : Nat) :=
  {initial d s with counter := min (initial d s).counter p}

def Use (i : Input) (s : Register.Ledger) (p : Nat) (r : Entry) (n : Nat) : Prop :=
  match r.way with
  | .bank b => n ≤ p ∧ Usable i.file s (.bank b) n
  | .net d =>
    let key := d.opposite.b.key
    ∃ k, Within (i.clause key) (s.offset key) k n ∧
      Walk i.file.law d i.file.time (version d) (start d s p) k n

def source (i : Input) (s : Register.Ledger) (r : Entry) : Nat :=
  match r.way with
  | .bank b => capacity i.file s (.bank b)
  | .net d =>
    let key := d.opposite.b.key
    allowance (i.clause key) (s.offset key) (total d s) (capacity i.file s (.net d))

theorem use_iff (i : Input) (s : Register.Ledger) (p : Nat) (r : Entry) (n : Nat) :
    Use i s p r n ↔ n ≤ p ∧ n ≤ source i s r := by
  cases eq : r.way with
  | bank b => simp only [Use,source,eq,usable_iff]
  | net d =>
    have inside : Inside d s (start d s p) := ⟨Nat.le_refl _,Nat.min_le_left ..⟩
    simp only [Use,source,eq,capacity,walk_iff _ _ _ s _ _ inside,
      allowance_iff _ _ _ _ _ (Instant.bounded ..)]
    simp only [start,initial,total,Nat.le_min]
    constructor
    · rintro ⟨k,h,x,⟨y,hp⟩,z⟩
      exact ⟨hp,⟨x,y⟩,k,h,z⟩
    · rintro ⟨hp,⟨x,y⟩,k,h,z⟩
      exact ⟨k,h,x,⟨y,hp⟩,z⟩




inductive Allocate {α : Type} (take : Nat → α → Nat → Prop) :
    Nat → Nat → List α → Nat → Prop where
  | nil (p b) : Allocate take p b [] 0
  | cons {p b a as x y} (one : take p a x) (fits : x ≤ b)
      (rest : Allocate take (p-x) (b-x) as y) :
      Allocate take p b (a::as) (x+y)

theorem allocate_iff {α : Type} (take : Nat → α → Nat → Prop) (value : α → Nat)
    (correct : ∀ p a n, take p a n ↔ n ≤ p ∧ n ≤ value a)
    (p b : Nat) (xs : List α) (n : Nat) :
    Allocate take p b xs n ↔ n ≤ p ∧ n ≤ b ∧ n ≤ sumBy value xs := by
  induction xs generalizing p b n with
  | nil =>
    constructor
    · intro h; cases h; simp
    · rintro ⟨_,_,h⟩
      rw [sumBy] at h
      rw [Nat.eq_zero_of_le_zero h]; exact .nil _ _
  | cons a as ih =>
    rw [sumBy]
    constructor
    · intro h
      cases h with
      | cons one fits rest =>
        have := (correct ..).mp one
        have tail := (ih ..).mp rest
        omega
    · intro h
      have eq : n = min n (value a) + (n-value a) := by omega
      rw [eq]
      exact .cons ((correct ..).mpr (by omega)) (by omega) ((ih ..).mpr (by omega))

def Group (i : Input) (s : Register.Ledger) (p : Nat) (g : Pool) (n : Nat) :=
  Allocate (Use i s) p g.budget g.rows n

def pool (i : Input) (s : Register.Ledger) (g : Pool) :=
  min g.budget (sumBy (source i s) g.rows)

theorem group_iff (i : Input) (s : Register.Ledger) (p : Nat) (g : Pool) (n : Nat) :
    Group i s p g n ↔ n ≤ p ∧ n ≤ pool i s g := by
  rw [Group,allocate_iff _ _ (use_iff i s),pool,Nat.le_min]

theorem noDoubleSpend {i : Input} {s : Register.Ledger} {p n : Nat} {g : Pool}
    (a : Reconciled i s) (mem : g ∈ i.file.inventory.pools) (h : Group i s p g n) :
    n ≤ p ∧ n + spent i s g ≤ i.opening g.fund ∧
    i.opening g.fund - (spent i s g + n) = g.budget - n := by
  have q := (a.funds g mem).1
  have l := (group_iff ..).mp h
  unfold pool at l
  omega


def Plan (i : Input) (s : Register.Ledger) (n : Nat) :=
  let p := Register.room s i.file.main
  Allocate (Group i s) p p i.file.inventory.pools n

def maximum (i : Input) (s : Register.Ledger) :=
  min (Register.room s i.file.main) (sumBy (pool i s) i.file.inventory.pools)


theorem plan_iff (i : Input) (s : Register.Ledger) (n : Nat) :
    Plan i s n ↔ n ≤ maximum i s := by
  simp only [Plan,allocate_iff _ _ (group_iff i s),maximum,Nat.le_min,and_self_left]

theorem greatest (i : Input) (s : Register.Ledger) (n : Nat) :
    n = maximum i s ↔ Plan i s n ∧ ∀ m, Plan i s m → m ≤ n := by
  simp only [plan_iff]
  constructor
  · rintro rfl; exact ⟨Nat.le_refl _,fun _ h => h⟩
  · intro h; exact Nat.le_antisymm h.1 (h.2 _ (Nat.le_refl _))

theorem legacy (i : Input) (s : Register.Ledger)
    (eq : ∀ g ∈ i.file.inventory.pools, ∀ r ∈ g.rows, source i s r = capacity i.file s r.way)
    (n : Nat) : Plan i s n ↔ Several.Plan i.file s n := by
  have congrSum {α : Type} (a b : α → Nat) (xs : List α)
      (same : ∀ x ∈ xs, a x = b x) : sumBy a xs = sumBy b xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [sumBy,sumBy,same x (by simp),ih (fun y m => same y (by simp [m]))]
  rw [plan_iff,Several.plan_iff,maximum,Several.maximum]
  have e : sumBy (pool i s) i.file.inventory.pools =
      sumBy (poolMax i.file s) i.file.inventory.pools := by
    apply congrSum
    intro g m
    rw [pool,poolMax,congrSum _ _ _ (eq g m)]
  rw [e]




inductive Series (c : Clause) (p : Rule) (d : Facts) (t : Moment) (w : World) :
    Nat → Nat → Bal → Nat → Prop where
  | done (u g b) : Series c p d t w u g b 0
  | next {u g b x y} (pos : 0 < x) (act : CanTake p d t w b x)
      (term : permits c u x = true) (limit : x ≤ g)
      (rest : Series c p d t w (u+x) (g-x) (after b x) y) :
      Series c p d t w u g b (x+y)

theorem withinStep (c : Clause) (u x k y : Nat) (pos : 0 < x) :
    Within c u (k+1) (x+y) ↔ permits c u x = true ∧ Within c (u+x) k y := by
  cases c <;> simp only [Within,permits,beq_iff_eq,decide_eq_true_eq,true_and,iff_self] <;>
    repeat' first | omega | split

theorem series_iff (c : Clause) (p : Rule) (d : Facts) (t : Moment) (w : World)
    (u g : Nat) (b : Bal) (n : Nat) :
    Series c p d t w u g b n ↔
      n ≤ g ∧ ∃ k, Within c u k n ∧ Walk p d t w b k n := by
  constructor
  · intro h
    induction h with
    | done => exact ⟨Nat.zero_le _,0,by cases c <;> simp [Within],.stop _ _⟩
    | next pos act term limit _ ih =>
      obtain ⟨le,k,fits,walk⟩ := ih
      exact ⟨by omega,k+1,(withinStep _ _ _ _ _ pos).mpr ⟨term,fits⟩,.step pos act walk⟩
  · rintro ⟨le,k,fits,walk⟩
    induction walk generalizing u g with
    | stop => exact .done _ _ _
    | step pos act _ ih =>
      obtain ⟨term,rest⟩ := (withinStep _ _ _ _ _ pos).mp fits
      exact .next pos act term (by omega) (ih _ _ (by omega) rest)

theorem reserved_iff (i : Input) (s : Register.Ledger) (p g : Nat)
    (name : String) (d : Facts) (n : Nat) :
    Use i s p ⟨name,.net d⟩ n ∧ n ≤ g ↔
      Series (i.clause d.opposite.b.key) i.file.law d i.file.time (version d)
        (s.offset d.opposite.b.key) g (start d s p) n := by
  rw [series_iff,and_comm]
  rfl

end Dogma.Secondary.Means.Instant.SeparateActs
