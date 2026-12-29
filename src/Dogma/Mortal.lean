import Dogma.UnityMove
import Dogma.PleaRank
set_option autoImplicit false
namespace Dogma.Mortal
open Cession (Side)



structure Link where
  personal : Bool
  otherwise : Bool
  deriving Repr, DecidableEq

structure Profile where
  debtor : Link
  creditor : Link
  deriving Repr, DecidableEq

def party (b : Bond) : Side → Person
  | .debtor => b.debtor
  | .creditor => b.creditor
def nature (p : Profile) : Side → Link
  | .debtor => p.debtor
  | .creditor => p.creditor

def strict (x : Link) := x.personal || x.otherwise

inductive Path where | singular | general
  deriving Repr, DecidableEq


def permits (p : Profile) (s : Side) (_ : Path) := !strict (nature p s)

theorem obstacle (p s k) :
    permits p s k=false ↔ (nature p s).personal=true ∨ (nature p s).otherwise=true := by
  cases h : nature p s with
  | mk a b => cases a <;> cases b <;> simp [permits,strict,h]

theorem neither (p s) :
    (∀ k, permits p s k=false) ↔ (nature p s).personal=true ∨ (nature p s).otherwise=true := by
  exact ⟨fun h => (obstacle ..).mp (h .general),fun h k => (obstacle ..).mpr h⟩

structure Death where
  estate : Key
  who : Person
  happened : Moment
  deriving Repr, DecidableEq

inductive State where | original | ended | estate deriving Repr, DecidableEq

def affected (b : Bond) (s : Side) (e : Death) (d : Moment) (real : Bool) :=
  party b s==e.who && e.happened.through d && real
def phase (b : Bond) (p : Profile) (s : Side) (e : Death) (d : Moment) (real : Bool) :=
  if affected b s e d real then
    if permits p s .general then State.estate else .ended
  else .original

theorem stays (b p s e d real) :
    phase b p s e d real=.original ↔
      party b s≠e.who ∨ e.happened.through d=false ∨ real=false := by
  by_cases h : party b s=e.who <;> cases k : e.happened.through d <;> cases real <;>
    cases u : permits p s .general <;> simp [phase,affected,h,k,u]

theorem ends (b p s e d real) :
    phase b p s e d real=.ended ↔ party b s=e.who ∧ e.happened.through d=true ∧ real=true ∧
      ((nature p s).personal=true ∨ (nature p s).otherwise=true) := by
  rw [←obstacle p s .general]
  have a : phase b p s e d real=.ended ↔ affected b s e d real=true ∧ permits p s .general=false := by
    cases h : affected b s e d real <;> cases k : permits p s .general <;> simp [phase,h,k]
  simp only [a,affected,Bool.and_eq_true,beq_iff_eq,and_assoc]

theorem succession (b p s e d real) :
    phase b p s e d real=.estate ↔ party b s=e.who ∧ e.happened.through d=true ∧ real=true ∧
      (nature p s).personal=false ∧ (nature p s).otherwise=false := by
  cases h : (nature p s).personal <;> cases k : (nature p s).otherwise <;>
    simp [phase,affected,permits,strict,h,k,and_assoc] <;> split <;> simp

theorem onlyOne (b p e d real) (h : b.debtor≠b.creditor) :
    phase b p .debtor e d real=.original ∨ phase b p .creditor e d real=.original := by
  simp only [stays,party]
  by_cases k : b.debtor=e.who
  · exact .inr (.inl fun u => h (k.trans u.symm))
  · exact .inl (.inl k)

def figures (n : Nat) : State → Nat × Nat × Nat
  | .original => (n,0,0) | .ended => (0,n,0) | .estate => (0,0,n)

theorem total (n : Nat) (s : State) :
    (figures n s).1+(figures n s).2.1+(figures n s).2.2=n := by
  cases s <;> simp [figures]

end Dogma.Mortal
