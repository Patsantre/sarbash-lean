import Dogma.RiskEvidence


set_option autoImplicit false
namespace Dogma.Indemnify.Measure
inductive Ceiling where | requireMethod | assumeActual deriving Repr, DecidableEq



structure Steps where
  threshold : Nat
  below : Nat
  reached : Nat
  deriving Repr, DecidableEq
def value (t : Steps) (n : Nat) :=
  if n=0 then 0 else if n<t.threshold then t.below else t.reached

def stable (t : Steps) (n : Nat) :=
  let good := value t n==t.reached
  good && (decide (t.threshold ≤ max 1 n) || value t n==t.below)

theorem allLater (t n) : stable t n=true ↔ ∀ m : Nat, value t (n+m)=value t n := by
  simp only [stable,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨i,j⟩ m
    by_cases p : n+m=0
    · have a : m=0 := by omega
      rw [a,Nat.add_zero]
    rw [value,if_neg p]
    split <;> omega
  intro h
  have r := h (t.threshold+1)
  have a : n+(t.threshold+1) ≠ 0 := by omega
  have b : ¬n+(t.threshold+1)<t.threshold := by omega
  rw [value,if_neg a,if_neg b] at r
  refine ⟨r.symm,?_⟩
  by_cases e : t.threshold≤max 1 n
  · exact Or.inl e
  have p := h (max 1 n-n)
  rw [value,if_neg (by omega),if_pos (by omega)] at p
  exact Or.inr p.symm

inductive Rule where
  | rate (r : Rate)
  | steps (t : Steps)
  deriving Repr, DecidableEq

def read (v : Ceiling) (r : Rate) : Option Rule :=
  match r with
  | .missing => none
  | .ceilingOnly m =>
    if v==.assumeActual then some (.rate (.fraction 10000 (some m))) else none
  | x => some (.rate x)

theorem specified (v r) : (∃ x, read v r=some x) ↔
    (∃ n, r=.fixed n) ∨ (∃ k h, r=.fraction k h) ∨
    v=.assumeActual ∧ ∃ n, r=.ceilingOnly n := by
  cases v <;> cases r <;> simp [read]

def applyTo (r : Rule) (n : Nat) :=
  match r with
  | .rate a => measure a n
  | .steps t => some (value t n)
def known (r : Rule) (n : Nat) (final : Bool) :=
  match r with
  | .rate a => settled a n final
  | .steps t => if final || stable t n then some (value t n) else none

theorem exact (r n b x) : known r n b=some x ↔
    ∀ m : Nat, (b=true → m=0) → applyTo r (n+m)=some x := by
  cases r with
  | rate a => exact settled_iff a n b x
  | steps t =>
    cases b
    · simp only [known,Bool.false_or,Defects.if_result,Option.some.injEq,allLater,applyTo]
      constructor
      · rintro ⟨h,rfl⟩ m _
        exact h m
      intro h
      have p : value t n=x := h 0 (by simp)
      exact ⟨fun m => (h m (by simp)).trans p.symm,p⟩
    simp [known,applyTo]

structure Supplement where
  contract : Deal
  duty : Key
  currency : Key
  agreed : Moment
  signature : Link
  accepted : Evidence
  steps : Steps
  deriving Repr, DecidableEq

def applies (a : Agreement) (s : Supplement) :=
  a.rate==Rate.missing && s.contract==a.contract && s.duty==a.duty &&
    s.currency==a.currency && s.agreed==a.agreed &&
    s.signature==link a && s.accepted==Evidence.yes

def methodOf (v : Ceiling) (a : Agreement) (z : Option Supplement) :=
  match z with
  | none => read v a.rate
  | some s => if applies a s then some (.steps s.steps) else none

def quote (v a z n b) := (methodOf v a z).bind fun r => known r n b

theorem agreed (v a z n b x) :
    quote v a z n b=some x ↔
      ∃ r, methodOf v a z=some r ∧ ∀ m : Nat, (b=true → m=0) → applyTo r (n+m)=some x := by
  simp only [quote,Option.bind_eq_some,exact]



theorem halfOdd (k v) (h : k%2=1) :
    read v (.fraction 5000 none)=some (.rate (.fraction 5000 none)) ∧
    known (.rate (.fraction 5000 none)) k true=none := by
  refine ⟨rfl,?_⟩
  cases e : known (.rate (.fraction 5000 none)) k true
  · rfl
  have p := (exact ..).mp e 0 (by simp)
  simp [applyTo,bargain] at p
  omega
end Dogma.Indemnify.Measure
