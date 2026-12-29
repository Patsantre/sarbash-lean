import Dogma.GuaranteeArithmetic
set_option autoImplicit false
namespace Dogma.Guarantee.Settlement.Samples



def clipped (ks : List Key) (lim : Nat) (u : Input) : Input :=
  fun k => if k∈ks then min lim (u k) else 0
def upto (p : Nat → Bool) : Nat → Bool
  | 0 => p 0
  | n+1 => p (n+1) && upto p n

theorem upto_iff (p m) :
    upto p m=true ↔ ∀ n, n≤m → p n=true := by
  induction m with
  | zero => simp [upto]
  | succ m ih =>
    rw [upto,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨a,b⟩ n h
      by_cases q : n=m+1
      · rw [q]; exact a
      · exact b n (by omega)
    · intro h
      exact ⟨h _ (by omega),fun n u => h n (by omega)⟩

def put (k : Key) (n : Nat) (u : Input) : Input :=
  fun i => if i=k then n else u i

def each (m : Nat) : List Key → (Input → Bool) → Bool
  | [], p => p (fun _ => 0)
  | k::ks,p => upto (fun n => each m ks (fun u => p (put k n u))) m

theorem takeOne (m ks p) (h : each m ks p=true) (u : Input) :
    p (clipped ks m u)=true := by
  induction ks generalizing p with
  | nil => simpa [each,clipped] using h
  | cons k ks ih =>
    rw [each,upto_iff] at h
    have a := ih _ (h (min m (u k)) (by omega))
    have e : clipped (k::ks) m u = put k (min m (u k)) (clipped ks m u) := by
      funext j
      by_cases q : j=k <;> simp [clipped,put,q]
    rw [e]; exact a

theorem allInputs (m ks p) (h : ∀ u, p u=true) : each m ks p=true := by
  induction ks generalizing p with
  | nil => exact h _
  | cons k ks ih =>
    rw [each,upto_iff]
    exact fun n _ => ih _ (fun u => h _)

def slot (ks : List Key) (m b : Nat) : Price → Bool
  | .observed k => decide (k∈ks ∧ b≤m)
  | _ => false

def covered (f : Feed) (d : Nat) (ks : List Key) (m : Nat) : Price → Bool
  | .fixed _ => true
  | .observed k => (f k d).isSome
  | .add a b | .subtract a b => covered f d ks m a && covered f d ks m b
  | .atMost b q => slot ks m b q || covered f d ks m q
  | .fromDay t a b => if d<t then covered f d ks m a else covered f d ks m b

theorem sameAmount (f d ks m q) (h : covered f d ks m q=true) (u) :
    amount (fill f (clipped ks m u) d) d q = amount (fill f u d) d q := by
  induction q with
  | fixed => rfl
  | observed k =>
    cases r : f k d <;> simp_all [covered,amount,fill]
  | add a b ia ib | subtract a b ia ib =>
    simp only [covered,Bool.and_eq_true] at h
    simp only [amount,ia h.1,ib h.2]
  | atMost b a ia =>
    rw [covered,Bool.or_eq_true] at h
    rcases h with h|h
    · cases a <;> simp only [slot,decide_eq_true_eq,Bool.false_eq_true] at h
      next k =>
        cases r : f k d <;> simp [amount,fill,r,clipped,h.1] <;> omega
    · simp only [amount,ia h]
  | fromDay c a b ia ib =>
    by_cases r : d<c
    · simp [covered,r] at h
      simp [amount,r,ia h]
    · simp [covered,r] at h
      simp [amount,r,ib h]
end Dogma.Guarantee.Settlement.Samples
