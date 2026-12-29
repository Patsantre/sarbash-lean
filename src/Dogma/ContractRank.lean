import Dogma.Subsidiary
import Dogma.Performance

set_option autoImplicit false
namespace Dogma.Priority.ContractRank

inductive Kind where | named | supply
  deriving Repr, DecidableEq
def subject : Kind → Subject
  | .named => .named
  | .supply => .supply
structure Layers where
  question : Inquiry
  sale : Finding
  contract : Finding
  deriving Repr, DecidableEq

def ranked (k : Kind) (q : Layers) : Record := fun
  | .sale => q.sale
  | .contract => q.contract
  | t => table (subject k) .time q.question t
def choose (b : Bond) (k : Kind) (q : Layers) : Option Disposition :=
  if b.debtor != b.creditor && b.basis == Ground.agreement then
    some (generalFor (subject k) (ranked k q) q.question.needed q.question.clashWithNature)
  else none

def Reach (b : Bond) (k : Kind) (q : Layers) :=
  b.debtor ≠ b.creditor ∧ b.basis = Ground.agreement ∧ q.question.needed = true ∧
  q.question.specific = .missing ∧ q.question.otherLaw = .missing ∧
  (k = .supply → q.sale = .missing) ∧ q.contract = .missing

def general := Disposition.consider (.reached .obligation (.resolved ⟨314,0⟩))

theorem reaches (b : Bond) (k : Kind) (q : Layers) :
    choose b k q = some general ↔ Reach b k q := by
  unfold choose
  split
  · next h =>
    obtain ⟨d,a⟩ := show b.debtor ≠ b.creditor ∧ b.basis = .agreement from by simpa using h
    cases k <;>
      simp [general,Reach,d,a,application_iff,subject,hierarchy,at_head,ranked,table,
        standard,layer,special_free,forbid,and_assoc]
  · next h =>
    simp at h
    simp [Reach]
    intro d a; exact False.elim (h d a)

theorem collapsed (k : Kind) (q : Inquiry) (b : Bond) (d : b.debtor ≠ b.creditor)
    (a : b.basis = .agreement) :
    choose b k ⟨q,.missing,.missing⟩ = some (consideration (subject k) .time q) := by
  have same : ranked k ⟨q,.missing,.missing⟩ = table (subject k) .time q := by
    funext t; cases t <;> rfl
  simp [choose,d,a,same,consideration]

open PerformanceExamples
def gap : Inquiry := ⟨.missing,.missing,false,true⟩
def found := Finding.resolved ⟨313,0⟩

theorem controls :
    choose price .named ⟨gap,.missing,found⟩ = some (.consider (.reached .contract found)) ∧
    consideration .named .time gap = general ∧
    choose price .supply ⟨gap,found,.missing⟩ = some (.consider (.reached .sale found)) ∧
    choose price .named ⟨gap,found,.missing⟩ = some general ∧
    choose price .named ⟨gap,.missing,.unknown⟩ =
      some (.consider (.reached .contract .unknown)) ∧
    choose {price with debtor := 10} .named ⟨gap,.missing,.missing⟩ = none ∧
    choose price .supply ⟨{gap with otherLaw := .excluded},.missing,.missing⟩ =
      some (.consider (.reached .supply .excluded)) := by decide
end Dogma.Priority.ContractRank
