import Dogma.JoinedOffer
set_option autoImplicit false

namespace Dogma.Joined



def insured (a : Allocation) (openAmount protectedAmount net : Nat) :=
  match a with
  | .free => min protectedAmount (openAmount-net)
  | .covered => protectedAmount-net

def Distribution (principal security net remaining : Nat) :=
  ∃ onFree onCovered, onFree+onCovered=net ∧ onFree≤principal-security ∧
    onCovered≤security ∧ remaining+onCovered=security

def Priority (mode : Allocation) (principal security net remaining : Nat) :=
  ∃ onFree onCovered, onFree+onCovered=net ∧ onFree≤principal-security ∧
    onCovered≤security ∧ remaining+onCovered=security ∧
    match mode with
    | .free => onCovered=0 ∨ onFree=principal-security
    | .covered => onFree=0 ∨ onCovered=security

theorem allocation (mode : Allocation) (n s q r : Nat) (secured : s≤n) (valid : q≤n) :
    insured mode n s q=r ↔ Priority mode n s q r := by
  cases mode
  · simp only [insured,Priority,Nat.min_def]
    constructor
    · intro h
      refine ⟨min (n-s) q,q-(n-s),?_⟩
      simp only [Nat.min_def]
      split at h <;> split <;> omega
    · rintro ⟨a,b,w⟩
      split <;> omega
  · simp only [insured,Priority]
    constructor
    · intro h
      refine ⟨q-s,min s q,?_⟩
      rw [Nat.min_def]
      split <;> omega
    · rintro ⟨a,b,w⟩;omega

theorem bounds (n s q r : Nat) (secured : s≤n) (valid : q≤n) :
    Distribution n s q r ↔ insured .covered n s q≤r ∧ r≤insured .free n s q := by
  simp only [insured,Nat.min_def,Distribution]
  constructor
  · rintro ⟨a,b,w⟩; split <;> omega
  · intro h
    refine ⟨q-(s-r),s-r,?_⟩
    split at h <;> omega

theorem sharp (n s q : Nat) (sec : s≤n) (valid : q≤n) :
    Distribution n s q (insured .covered n s q) ∧
    Distribution n s q (insured .free n s q) ∧
    (insured .covered n s q < insured .free n s q ↔ 0<s ∧ s<n ∧ 0<q ∧ q<n) := by
  rw [bounds _ _ _ _ sec valid,bounds _ _ _ _ sec valid]
  simp only [insured,Nat.min_def]
  split <;> omega

namespace Events

def remainder (f : Events) (p : Plan) := f.afterCash-f.actual p
def cover (f : Events) (p : Plan) := insured p.toward f.afterCash f.cashCover (f.actual p)

theorem cover_exact (f : Events) (h : f.Admissible) (p : Plan) (r : Nat) :
    f.cover p=r ↔ Priority p.toward f.afterCash f.cashCover (f.actual p) r := by
  have a : f.afterCash+f.paid=f.principal.amount := f.residual_face.1
  have z : f.cashCover≤f.afterCash := by
    rw [f.firstFree h]
    exact Nat.le_trans (Nat.min_le_right _ _) (by omega)
  exact allocation _ _ _ _ _ z (f.debitLimit p f.letter).1

theorem security_limit (f : Events) (h : f.Admissible) (p : Plan) :
    f.cover p≤f.remainder p ∧ f.cover p≤f.cashCover ∧ f.cashCover≤f.security.limit ∧
    (f.actual p=0 → f.cover p=f.cashCover) := by
  obtain ⟨a,b,g,i,j,k,_⟩ := (f.cover_exact h p (f.cover p)).mp rfl
  have s : f.afterCash+f.paid=f.principal.amount := f.residual_face.1
  have d : f.cashCover≤f.security.limit := by rw [f.firstFree h]; exact Nat.min_le_left _ _
  have l : f.cashCover≤f.afterCash := by
    rw [f.firstFree h]
    exact Nat.le_trans (Nat.min_le_right _ _) (by omega)
  unfold remainder
  omega

theorem insensitive (f : Events) (p : Plan) (a : Allocation) :
    f.actual {p with toward:=a}=f.actual p ∧ f.possible {p with toward:=a}=f.possible p ∧
    f.remainder {p with toward:=a}=f.remainder p := ⟨rfl,rfl,rfl⟩

theorem split_iff (f : Events) (h : f.Admissible) (p : Plan) :
    f.cover {p with toward:=.covered}<f.cover {p with toward:=.free} ↔
      0<f.cashCover ∧ f.cashCover<f.afterCash ∧ 0<f.actual p ∧ f.actual p<f.afterCash := by
  have l : f.cashCover≤f.afterCash := by
    have a : f.afterCash+f.paid=f.principal.amount := f.residual_face.1
    rw [f.firstFree h]
    exact Nat.le_trans (Nat.min_le_right _ _) (by omega)
  exact (sharp f.afterCash f.cashCover (f.actual p) l (f.debitLimit p f.letter).1).2.2

theorem full (f : Events) (h : f.Admissible) (p : Plan)
    (eq : f.security.limit=f.principal.amount) : f.cover p=f.remainder p := by
  have k : f.afterCash+f.paid=f.principal.amount := f.residual_face.1
  have z : f.cashCover=f.afterCash := by
    rw [f.firstFree h,eq,Nat.min_eq_right (Nat.sub_le _ _)]
    omega
  unfold cover remainder
  rw [z]
  cases p.toward <;> simp [insured,Nat.min_eq_right (Nat.sub_le _ _)]
end Events
end Dogma.Joined
