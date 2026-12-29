import Dogma.RiskMerits


set_option autoImplicit false
namespace Dogma.Indemnify.Increase.Record

inductive Status where
  | awaitingAct (gross : Nat) (objection : Outcome)
  | adjudicated (gross award : Nat)
  deriving DecidableEq, Repr

def examined (f : File) (w : Window) := f.act.any fun j => j.known.through w.seen

def initial (f : File) (w : Window) (xs : List Loss) (b : Option Ballots.Record) :=
  Ballots.result {w with seen:=Redress.Fault.record f.close w.seen} f.terms f.matter xs b

def examine (v : Reading) (o : Order) (f : File) (w : Window)
    (xs : List Loss) (b : Option Ballots.Record) :=
  if occurs .both .included f.terms f.matter w.cut then
    if examined f w then
      (decided v o f w xs b).map fun z => Status.adjudicated z.1 z.2
    else
      (initial f w xs b).map fun n => Status.awaitingAct n (waiting v f n w.seen)
  else none

theorem merits (v o f w xs b z) (h : examine v o f w xs b=some z) :
    f.terms.ownValid=true ∧ f.terms.contract=f.matter.contract ∧
    f.terms.risk=f.matter.risk ∧ f.terms.target=f.matter.target ∧
    f.terms.agreed.through f.matter.date=true ∧ f.matter.date.through w.cut=true := by
  unfold examine at h
  split at h
  · rename_i k
    obtain ⟨_,g,_,_,d,e,u,p,q,_⟩ := (Indemnify.event ..).mp k
    exact ⟨g,d,e,u,p,q⟩
  contradiction

theorem award (v o f w xs b n r) :
    examine v o f w xs b=some (.adjudicated n r) ↔ decided v o f w xs b=some (n,r) := by
  constructor
  · simp only [examine]
    split
    · split
      · rw [Option.map_eq_some']
        rintro ⟨⟨g,z⟩,k,e⟩
        cases e;exact k
      · cases initial f w xs b <;> simp
    · simp
  intro h
  have j := h
  simp only [decided,bind,Option.bind_eq_some,Defects.if_result,Bool.and_eq_true,
    Option.some.injEq,Prod.mk.injEq] at j
  obtain ⟨k,m,_,_,⟨⟨⟨⟨vis,_⟩,g⟩,_⟩,_⟩,_⟩ := j
  simp [examine,examined,m,Option.any,vis,g,h]

theorem reduced (v o f w xs b n r) (lt : r<n) :
    examine v o f w xs b=some (.adjudicated n r) ↔ Reduced v o f w xs b n r := by
  rw [award,decided_iff _ _ _ _ _ _ _ _ lt]

theorem beforeAct (v o f w xs b n k) :
    examine v o f w xs b=some (.awaitingAct n k) ↔
      occurs .both .included f.terms f.matter w.cut=true ∧ examined f w=false ∧
      initial f w xs b=some n ∧ waiting v f n w.seen=k := by
  cases g : occurs .both .included f.terms f.matter w.cut <;>
    cases h : examined f w <;> cases j : initial f w xs b <;>
    cases r : decided v o f w xs b <;> simp [examine,g,h,j,r]
  all_goals rintro rfl; rfl

namespace Trials
open Indemnify.Trials (court window bundle day)
open Increase.Trials (file reduction)
def test (f : File) (w := window) := examine .claimant .noFormula f w bundle none
def foreignFile (f : File) := {f with matter:={f.matter with contract:=32}}
def voided (f : File) := {f with terms:={court with ownValid:=false}}
theorem invalid :
    test (file 1 1 65000)=some (.adjudicated 80000 65000) ∧
    test (voided (file 1 1 65000))=none ∧ test (foreignFile (file 1 1 65000))=none ∧
    test (file 1 0 65000)=none ∧ test (file 1 0 80000)=some (.adjudicated 80000 80000) ∧
    test (foreignFile (file 1 0 80000))=none ∧ test (voided (file 1 0 80000))=none ∧
    test (foreignFile (file 0 0 0))=none ∧ test (voided (file 0 0 0))=none ∧
    test (file 0 0 0)=some (.awaitingAct 80000 (.confirmed 80000)) ∧
    test (file 1 1 0)=some (.awaitingAct 80000 .waiting) ∧
    test (file 1 1 65000) {window with seen:=day 19}=some (.awaitingAct 80000 .waiting) ∧
    test {file 1 1 65000 with act:=some {reduction 65000 with deal:=32}}=none := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Indemnify.Increase.Record
