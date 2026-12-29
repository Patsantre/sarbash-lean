import Dogma.GridTape




set_option autoImplicit false
namespace Dogma.Plural.JointDuty
open Parties

structure Reasons where
  statutory : Bool := false
  agreed : Bool := false
  indivisible : Bool := false
  enterprise : Bool := false
  displaced : Bool := false
  deriving Repr, DecidableEq

def direct (r : Reasons) := r.statutory || r.agreed || r.indivisible
def applies (r : Reasons) := direct r || (r.enterprise && !r.displaced)
def Supported (r : Reasons) :=
  r.statutory = true ∨ r.agreed = true ∨ r.indivisible = true ∨
    (r.enterprise = true ∧ r.displaced = false)

theorem applies_iff (r : Reasons) : applies r = true ↔ Supported r := by
  simp [applies,direct,Supported,or_assoc]

def determined (f : File) (s : SideKind) (r : Reasons) :=
  wellFormed f && (f.side s).plural && applies r

theorem determined_iff (f : File) (s : SideKind) (r : Reasons) :
    determined f s r = true ↔ Frame f ∧ (∃ p ∈ (f.side s).ids, ∃ q ∈ (f.side s).ids, p ≠ q) ∧
      Supported r := by simp [determined,frame_iff,plural_iff,applies_iff,and_assoc]

theorem precedence (r : Reasons) (p : direct r = true) (b : Bool) :
    applies {r with displaced:=b} = true := by
  simp [applies, show direct {r with displaced:=b} = true from p]

def limit (v : Reading) (f : File) (s : SideKind) (r : Reasons)
    (a : Option Agreement) (p : Person) : Option Nat :=
  if wellFormed f && (f.side s).member p then
    if determined f s r then some f.face else due v f s p a
  else none

theorem limit_iff (v : Reading) (f : File) (s : SideKind) (r : Reasons)
    (a : Option Agreement) (p : Person) (n : Nat) :
    limit v f s r a p = some n ↔ Frame f ∧ p ∈ (f.side s).ids ∧
     ((determined f s r = true ∧ n = f.face) ∨
       (determined f s r = false ∧ ∃ xs, Agrees f s (terms v f s a) xs ∧ (p,n) ∈ xs)) := by
  rw [← frame_iff,← member_iff,← right_iff]
  cases h : wellFormed f <;> cases g : (f.side s).member p <;>
    cases w : determined f s r <;> simp [limit,h,g,w]
  exact eq_comm

def tryPart (r : Reasons) (face limit request : Nat) :=
  decide (0 < request ∧ request ≤ limit) && (!r.indivisible || request == face)

theorem tryPart_iff (r : Reasons) (face cap n : Nat) :
    tryPart r face cap n = true ↔ 0 < n ∧ n ≤ cap ∧ (r.indivisible = false ∨ n = face) := by
  simp [tryPart,and_assoc]

namespace Archive
open Obligations.PluralObligation
def original (r : Reasons) : Grounds :=
  ⟨r.statutory || r.agreed,r.indivisible,r.enterprise,r.displaced⟩

theorem regime (r : Reasons) : (original r).regime = .solidary ↔ Supported r := by
  rw [← applies_iff]
  change (if applies r then Regime.solidary else .several) = .solidary ↔ _
  cases applies r <;> decide

theorem both (r : Reasons) (s : Supported r) (n face : Nat) (xs : Option (Obligations.PluralObligation.Division n face)) :
    debtorExposure (original r) n face xs = some .solidaryDebtors ∧
    creditorExposure (original r) n face xs = some .solidaryCreditors := by
  simp [debtorExposure,creditorExposure,(regime r).mpr s]
end Archive

structure Clause where
  deal : Deal
  debts : List Key
  side : SideKind
  accepted : Bool
  deriving Repr, DecidableEq

def binds (f : File) (s : SideKind) (terms : List Clause) :=
  terms.any (fun a => a.deal == f.deal && decide (f.key ∈ a.debts) && a.side == s && a.accepted)

theorem binds_iff (f : File) (s : SideKind) (terms : List Clause) :
    binds f s terms = true ↔ ∃ a ∈ terms, a.deal = f.deal ∧ f.key ∈ a.debts ∧ a.side = s ∧
      a.accepted = true := by
  simp [binds,List.any_eq_true,and_assoc]

inductive Link where | transaction | members
  deriving Repr, DecidableEq
def business (v : Link) (f : File) (s : SideKind) (entrepreneurs : List Person) :=
  match v with
  | .transaction => (f.group.payers.ids ++ f.group.holders.ids).any (fun p => decide (p ∈ entrepreneurs))
  | .members => (f.side s).ids.all (fun p => decide (p ∈ entrepreneurs))

theorem scope (f : File) (s : SideKind) (xs : List Person) :
    (business .transaction f s xs = true ↔
      ∃ p, (p ∈ f.group.payers.ids ∨ p ∈ f.group.holders.ids) ∧ p ∈ xs) ∧
    (business .members f s xs = true ↔ ∀ p ∈ (f.side s).ids, p ∈ xs) := by
  simp only [business,List.any_eq_true,List.all_eq_true,Joint.append,decide_eq_true_eq,and_self]

def unresolved (f : File) (s : SideKind) (r : Reasons) (e : Evidence) :=
  e.options.map (fun b => determined f s {r with displaced:=b})

theorem unresolved_iff (f : File) (s : SideKind) (r : Reasons) (e : Evidence) (b : Bool) :
    b ∈ unresolved f s r e ↔ ∃ u, e.allows u = true ∧
      (determined f s {r with displaced:=u}) = b := by
  simp [unresolved,List.mem_map,Evidence.option_iff]

end Dogma.Plural.JointDuty
