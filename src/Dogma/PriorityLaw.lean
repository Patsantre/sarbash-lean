import Dogma.WarningAmount
set_option autoImplicit false




namespace Dogma.Secondary.Special
inductive Office where | institution | publicCompany | other
  deriving DecidableEq, Repr
inductive Reading where | together | either
  deriving DecidableEq, Repr
structure Estate where
  kind : Office
  owner : Person
  refused : Nat
  attachable : Nat
  exempt : Nat
  deriving Repr, DecidableEq

def owner (v : Reading) (a : Relation) (b : Estate) :=
  (b.kind == .institution || b.kind == .publicCompany) && b.owner == a.additional &&
  decide (b.refused ≤ a.debt.units) &&
  match v with
  | .together => decide (0 < b.refused ∧ b.attachable < a.debt.units)
  | .either => decide (0 < b.refused ∨ b.attachable < a.debt.units)

theorem owner_iff (a : Relation) (b : Estate) :
    owner .together a b = true ↔
      (b.kind = .institution ∨ b.kind = .publicCompany) ∧ b.owner = a.additional ∧
      b.refused ≤ a.debt.units ∧ 0 < b.refused ∧ b.attachable < a.debt.units := by
  simp [owner,and_assoc]

theorem exempt (v : Reading) (a : Relation) (b : Estate) (n : Nat) :
    owner v a {b with exempt:=n} = owner v a b := rfl

structure Grant where
  key : Key
  beneficiary : Person
  obligor : Person
  starts : Moment
  last : Moment
  limit : Nat
  proof : Bool
  deriving DecidableEq, Repr

def effective (a : Relation) (t : Moment) (g : Grant) :=
  g.proof && g.key == a.debt.key && g.beneficiary == a.debt.creditor &&
  g.obligor == a.additional && g.starts.through t && t.through g.last

inductive Law where
  | general
  | maximum (n : Nat)
  | replaceCall (g : Grant)
  | unknown
  deriving DecidableEq, Repr

def first (a : Relation) (due cut : Moment) (h : Option History) : Law → Option Nat
  | .general | .maximum _ => prelim .citation .receipt a due cut h
  | .replaceCall g => some (if existsAt .citation a cut && effective a cut g
      then min a.debt.units g.limit else 0)
  | .unknown => none

def cap (a : Relation) : Law → Nat
  | .maximum n => min n a.bound
  | _ => a.bound

def net (a : Relation) (due cut : Moment) (h : Option History) (v : Law) (available : Nat) : Option Nat :=
  (first a due cut h v).map fun n => min (cap a v) (n - available)

theorem narrowed (a : Relation) (due cut : Moment) (h : Option History) (n q : Nat) :
    first a due cut h (.maximum n) = first a due cut h .general ∧
    net a due cut h (.maximum n) q = (net a due cut h .general q).map (min n) := by
  simp only [net,cap,first]
  cases prelim .citation .receipt a due cut h <;> simp [Nat.min_assoc]

theorem substitute (a : Relation) (due cut : Moment) (h : Option History) (g : Grant)
    (q n : Nat) (pos : 0 < n) :
    (∃ z, net a due cut h (.replaceCall g) q = some z ∧ n ≤ z) ↔
      Established .citation a cut ∧ g.proof = true ∧ g.key = a.debt.key ∧
        g.beneficiary = a.debt.creditor ∧ g.obligor = a.additional ∧
        g.starts.through cut = true ∧ cut.through g.last = true ∧
        n ≤ a.bound ∧ n+q ≤ a.debt.units ∧ n+q ≤ g.limit := by
  simp only [net,first,cap,Option.map,Option.some.injEq]
  have l (x : Nat) : (∃ z, min a.bound (x-q) = z ∧ n ≤ z) ↔
      n ≤ a.bound ∧ n+q ≤ x := by simp;omega
  rw [l]
  generalize hx : (existsAt .citation a cut && effective a cut g) = b
  cases b with
  | true =>
    simp [source_iff,effective,and_assoc] at hx
    simp [hx.1,hx.2.1,hx.2.2.1,hx.2.2.2.1,hx.2.2.2.2.1,hx.2.2.2.2.2.1,hx.2.2.2.2.2.2]
    omega
  | false =>
    have k : ¬(existsAt .citation a cut && effective a cut g) = true := by rw [hx];decide
    simp only [Bool.and_eq_true,source_iff,effective,beq_iff_eq,and_assoc] at k
    simp only [Bool.false_eq_true,if_false]
    constructor
    · intro h;omega
    · rintro ⟨u,v,w,x,y,z,m,_⟩;exact False.elim (k ⟨u,v,w,x,y,z,m⟩)

end Dogma.Secondary.Special
