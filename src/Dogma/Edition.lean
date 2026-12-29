


set_option autoImplicit false
namespace Dogma.Edition

structure Point where
  opening : String
  closing : String
  number : Nat × Nat
  article : Nat × Nat
  citeNumber : Nat × Nat
  citeArticle : Nat × Nat
  bold : Bool
  deriving DecidableEq, Repr

def differs (p : Point) := p.number != p.citeNumber || p.article != p.citeArticle

def flagged (ps : List Point) := (ps.filter differs).map Point.closing

theorem discrepancy_iff (ps : List Point) (id : String) :
    id ∈ flagged ps ↔ ∃ p ∈ ps, (p.number ≠ p.citeNumber ∨ p.article ≠ p.citeArticle) ∧
      p.closing = id := by
  simp [flagged,List.mem_map,List.mem_filter,differs,and_assoc]

theorem highlighted_iff (ps : List Point) :
    ps.all Point.bold = true ↔ ∀ p ∈ ps, p.bold = true := List.all_eq_true

inductive Treatment where | separate | mentioned
  deriving DecidableEq, Repr
inductive Topic where | pledge | retention | remaining
  deriving DecidableEq, Repr

def included (whereUsed : Treatment) (subject : Topic) :=
  whereUsed == .mentioned || subject == .remaining

theorem boundary (w : Treatment) (s : Topic) :
    included w s = false ↔ w = .separate ∧ (s = .pledge ∨ s = .retention) := by
  cases w <;> cases s <;> decide

end Dogma.Edition
