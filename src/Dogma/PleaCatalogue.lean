import Dogma.Plea





set_option autoImplicit false
namespace Dogma.Personal.Plea.Catalogue
open Obligations.Surety (DebtorPosition)

structure Term where
  ground : Option Key
  ceiling : Nat
  deriving Repr, DecidableEq
structure Writing where
  creditor : Bool
  surety : Bool
  restrictions : List Term
  deriving Repr, DecidableEq

def reaches (a : Term) (g : Key) := a.ground.isNone || a.ground==some g
def signed (w : Writing) := w.creditor && w.surety
def cap (as_ : List Term) (g : Key) (n : Nat) : Nat :=
  match as_ with
  | [] => n
  | z::zs =>
    let u := cap zs g n
    if reaches z g then min z.ceiling u else u

theorem allows (as_ g n k) : k≤cap as_ g n ↔ k≤n ∧
    ∀ u ∈ as_, reaches u g=true → k≤u.ceiling := by
  induction as_ with
  | nil => simp [cap]
  | cons x xs ih =>
    cases h : reaches x g <;> simp [cap,h,Nat.le_min,ih,and_comm,and_assoc,and_left_comm]

def limit (w : Writing) (g : Key) (n : Nat) :=
  if signed w then cap w.restrictions g n else n

theorem narrows (w g n) : limit w g n<n ↔
    signed w=true ∧ ∃ z ∈ w.restrictions, reaches z g=true ∧ z.ceiling<n := by
  cases h : signed w with
  | false => simp [limit,h]
  | true =>
    simp only [limit,h,if_true,true_and,← Nat.not_le,allows,Nat.le_refl]
    constructor
    · intro e
      exact Classical.byContradiction fun a => e (fun z b c =>
        Classical.byContradiction fun l => a ⟨z,b,c,l⟩)
    rintro ⟨z,b,c,l⟩ r; exact l (r z b c)

def void (v : View) (w : Writing) :=
  v==.combined && signed w && decide (w.restrictions≠[])



theorem invalid (w) : void .combined w=true ↔
    ∃ g n, 0<n ∧ limit w g n<n := by
  simp only [void,beq_self_eq_true,true_and,Bool.and_eq_true,decide_eq_true_eq,narrows]
  constructor
  · rintro ⟨a,h⟩
    cases l : w.restrictions with
    | nil => exact False.elim (h l)
    | cons z zs =>
      refine ⟨z.ground.getD 0,z.ceiling+1,Nat.succ_pos _,a,z,by simp [l],?_,Nat.lt_succ_self _⟩
      cases b : z.ground <;> simp [reaches,b]
  rintro ⟨_,_,_,a,z,h,_⟩
  exact ⟨a,fun e => by rw [e] at h;cases h⟩

def entitled (v : View) (w : Writing) (g : Key) (n : Nat)
    (_s : DebtorPosition) :=
  match v with
  | .personal => 0
  | .clause => limit w g n
  | .combined => if void v w then n else limit w g n

theorem restored (w g n s) : entitled .combined w g n s=n := by
  by_cases k : signed w=true
  · cases h : w.restrictions <;> simp [entitled,void,limit,k,h,cap]
  simp [entitled,void,limit,k]

theorem noWaiver (v w g n) (a b : DebtorPosition) :
    entitled v w g n a=entitled v w g n b := rfl

theorem gap (w g n a b) :
    entitled .clause w g n a < entitled .combined w g n b ↔
      signed w=true ∧ ∃ z ∈ w.restrictions, reaches z g=true ∧ z.ceiling<n := by
  rw [restored]
  exact narrows w g n

def oppose (v : View) (w : Writing) (g : Key) (n : Nat) (s : DebtorPosition)
    (raised : Nat) := if raised ≤ entitled v w g n s then some raised else none

theorem canPlead (w g n s q r) :
    oppose .combined w g n s q=some r ↔ q≤n ∧ q=r := by
  simp [oppose,restored]

def ban (b : Bool) : Writing := ⟨true,true,if b then [⟨none,0⟩] else []⟩
theorem oldRule (x v b g s) :
    entitled v (ban b) g (withheld x) s=borrowed v x b s := by
  cases v <;> cases b <;> simp [entitled,ban,limit,void,signed,cap,reaches,borrowed]

end Dogma.Personal.Plea.Catalogue
