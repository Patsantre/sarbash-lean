import Dogma.Components



set_option autoImplicit false
namespace Dogma.Amount
open Components

inductive Sequence where
  | ordinary | costsCapital | chargeFirst | chargeCapital | capitalFirst | capitalCharge
  deriving Repr, DecidableEq
inductive Position where | first | second | third | last
  deriving Repr, DecidableEq
structure Order where
  order : Sequence := .ordinary
  sanction : Position := .last
  deriving Repr, DecidableEq

def arrange (s : Sequence) (r : Parts) : Parts :=
  match s with
  | .ordinary => r
  | .costsCapital => ⟨r.costs,r.capital,r.charge,r.late⟩
  | .chargeFirst => ⟨r.charge,r.costs,r.capital,r.late⟩
  | .chargeCapital => ⟨r.charge,r.capital,r.costs,r.late⟩
  | .capitalFirst => ⟨r.capital,r.costs,r.charge,r.late⟩
  | .capitalCharge => ⟨r.capital,r.charge,r.costs,r.late⟩

def inverse : Sequence → Sequence
  | .chargeCapital => .capitalFirst
  | .capitalFirst => .chargeCapital
  | s => s

def slot (p : Position) (r : Parts) : Parts :=
  match p with
  | .first => ⟨r.late,r.costs,r.charge,r.capital⟩
  | .second => ⟨r.costs,r.late,r.charge,r.capital⟩
  | .third => ⟨r.costs,r.charge,r.late,r.capital⟩
  | .last => r

def restore (p : Position) (r : Parts) : Parts :=
  match p with
  | .first => ⟨r.charge,r.capital,r.late,r.costs⟩
  | .second => ⟨r.costs,r.capital,r.late,r.charge⟩
  | .third => ⟨r.costs,r.charge,r.late,r.capital⟩
  | .last => r

def toRank (k : Order) (r : Parts) := slot k.sanction (arrange k.order r)
def fromRank (k : Order) (r : Parts) := arrange (inverse k.order) (restore k.sanction r)

theorem exactOrder (k : Order) (r : Parts) :
    fromRank k (toRank k r) = r ∧ toRank k (fromRank k r) = r := by
  cases k with
  | mk a b => cases a <;> cases b <;> exact ⟨rfl,rfl⟩

theorem equal_total (k : Order) (r : Parts) : (toRank k r).total = r.total := by
  have a (s : Sequence) (x : Parts) : (arrange s x).total = x.total := by
    cases s <;> simp only [Parts.total,arrange] <;> omega
  have b (p : Position) (x : Parts) : (slot p x).total = x.total := by
    cases p <;> simp only [Parts.total,slot] <;> omega
  exact (b _ _).trans (a _ _)

def applyPayment (k : Order) (s : Parts) (p : Nat) :=
  fromRank k (distribute (toRank k s) p)

def Within (x y : Parts) :=
  x.costs ≤ y.costs ∧ x.charge ≤ y.charge ∧ x.capital ≤ y.capital ∧ x.late ≤ y.late

theorem withinRank (k : Order) (x y : Parts) :
    Within (toRank k x) (toRank k y) ↔ Within x y := by
  have a (s : Sequence) (r z : Parts) :
      Within (arrange s r) (arrange s z) ↔ Within r z := by
    cases s <;> simp only [arrange,Within] <;> omega
  have b (p : Position) (r z : Parts) :
      Within (slot p r) (slot p z) ↔ Within r z := by
    cases p <;> simp only [slot,Within] <;> omega
  exact (b _ _ _).trans (a _ _ _)

def Priority (s x : Parts) :=
  (0 < x.charge+x.capital+x.late → x.costs = s.costs) ∧
  (0 < x.capital+x.late → x.charge = s.charge) ∧
  (0 < x.late → x.capital = s.capital)

def Applied (k : Order) (s : Parts) (p : Nat) (x : Parts) :=
  Within x s ∧ x.total = min p s.total ∧ Priority (toRank k s) (toRank k x)

theorem apply_iff (k : Order) (s : Parts) (p : Nat) (x : Parts) :
    applyPayment k s p = x ↔ Applied k s p x := by
  have u (y : Parts) : fromRank k y = x ↔ y = toRank k x := by
    constructor
    · rintro rfl
      exact (exactOrder _ _).2.symm
    · rintro rfl
      exact (exactOrder _ _).1
  rw [applyPayment,u,ranked_iff,Applied,← withinRank k x s]
  simp only [Ranked,Within,Priority,equal_total,and_assoc]

theorem capacity (k : Order) (s : Parts) (p : Nat) :
    Within (applyPayment k s p) s ∧ (applyPayment k s p).total + (p-s.total) = p := by
  obtain ⟨a,b,_⟩ := (apply_iff k s p _).mp rfl
  exact ⟨a,by omega⟩

def rest (s x : Parts) : Parts :=
  ⟨s.costs-x.costs,s.charge-x.charge,s.capital-x.capital,s.late-x.late⟩

theorem rest_rank (k : Order) (s x : Parts) :
    toRank k (rest s x) = rest (toRank k s) (toRank k x) := by
  cases k with
  | mk a b => cases a <;> cases b <;> rfl

theorem subtract (s x : Parts) (h : Within x s) :
    (rest s x).total + x.total = s.total := by
  simp only [rest,Parts.total,Within] at *
  omega

def remains (k : Order) (s : Parts) (p : Nat) := rest s (applyPayment k s p)

theorem balance (k : Order) (s : Parts) (p : Nat) :
    (remains k s p).total = s.total-p := by
  obtain ⟨u,g,_⟩ := (apply_iff k s p _).mp rfl
  have h := subtract _ _ u
  unfold remains
  omega

theorem same_order (s : Parts) (p : Nat) :
    applyPayment {} s p = distribute s p := by rfl

end Dogma.Amount
