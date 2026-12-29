import Dogma.RetryPaperReadiness
set_option autoImplicit false
namespace Dogma.RetryPaper.Readiness.SeparateRequest
open Redress Redress.Cooperate





inductive Reading where | serial | event
  deriving Repr, DecidableEq

def matchesPaper (v : Reading) (f : File) (e : Pair) :=
  (e.2.original == f.paper.map Receipt.DebtPaper.number ||
    (v == .event && e.2.denial.act == .issue && e.2.original.isNone)) &&
    f.paper.all (fun p => Receipt.relates f.debt p e.1.act.time)

def Identifies (v : Reading) (f : File) (e : Pair) :=
  (e.2.original = f.paper.map Receipt.DebtPaper.number ∨
    (v = .event ∧ e.2.denial.act = .issue ∧ e.2.original = none)) ∧
    ∀ d, f.paper=some d → Receipt.Issued f.debt d e.1.act.time

theorem matches_iff (v f e) : matchesPaper v f e = true ↔ Identifies v f e := by
  cases u : f.paper <;> cases b : e.2.original <;>
    simp [matchesPaper,Identifies,u,b,Option.all,Receipt.issued_iff,and_assoc]

theorem serial (f e) : Identifies .serial f e ↔ Identified f e := by
  simp [Identifies,Identified]

theorem other {e : Pair} (a : e.2.denial.act ≠ .issue ∨ e.2.original ≠ none) (f v) :
    Identifies v f e ↔ Identified f e := by
  rcases a with b|b <;> simp [Identifies,Identified,b]

def readyToHold (f : File) (e : Pair) (u : Moment) :=
  if registered f e then Receipt.hold (facts f e u) f.mode else none

def Eligible (f : File) (e : Pair) (u : Moment) :=
  Filed f e ∧ Receipt.Denied (bare f e) f.mode ∧ f.ready=true ∧
    (start e).through u=true ∧ BeforeEnd f e u

theorem ready_iff (f e u n) :
    readyToHold f e u = some n ↔ Eligible f e u ∧ e.1.act.what.units=n := by
  rw [readyToHold,Defects.if_result,Receipt.hold_iff,denied_iff]
  change (_ ∧ _ ∧ able f u=true ∧ false=false ∧ e.1.act.what.units=n) ↔ _
  simp only [Eligible,registered_iff,able_iff,←finish_iff,finish,
    earlier_min,true_and,and_assoc,and_left_comm,and_comm]

def stops (f : File) (e : Pair) (u : Moment) := (readyToHold f e u).isSome

theorem stops_iff (f e u) : stops f e u = true ↔ Eligible f e u := by
  have a : ∀ x : Option Nat, x.isSome = true ↔ ∃ n, x = some n := by
    intro x;cases x <;> simp
  simp only [stops,a,ready_iff]
  exact ⟨fun ⟨_,p,_⟩ => p,fun h => ⟨_,h,rfl⟩⟩

def qualifies (v : Reading) (f : File) (e : Pair) (u : Moment) :=
  stops f e u && matchesPaper v f e

def Relevant (v : Reading) (f : File) (e : Pair) (u : Moment) :=
  Eligible f e u ∧ Identifies v f e

theorem qualifies_iff (v f e u) : qualifies v f e u = true ↔ Relevant v f e u := by
  simp only [qualifies,Relevant,Bool.and_eq_true,stops_iff,matches_iff]

theorem original (f e u) : Relevant .serial f e u ↔ Active f e u := by
  simp only [Relevant,serial,Active,Ground,Eligible,and_assoc,and_left_comm,and_comm]



def resolved (v : Reading) (f : File) (u : Moment) :=
  v == .serial || (pairs f).all (fun e => !stops f e u || matchesPaper v f e)

def Clear (v : Reading) (f : File) (u : Moment) :=
  v = .serial ∨ ∀ e ∈ pairs f, Eligible f e u → Identifies v f e

private theorem implication (p q : Prop) : (¬p ∨ q) ↔ (p → q) := by
  by_cases a : p <;> simp [a]

theorem resolved_iff (v f u) : resolved v f u = true ↔ Clear v f u := by
  simp only [resolved,Clear,Bool.or_eq_true,beq_iff_eq,List.all_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,stops_iff,matches_iff,implication]

def isolated (v : Reading) (f : File) (xs : Log) (u : Moment) :=
  (pairs f).all fun e => !qualifies v f e u || xs.all fun x =>
    !directed f e u x || x.address.whenAt != start e

def Ordered (v : Reading) (f : File) (xs : Log) (u : Moment) :=
  ∀ e ∈ pairs f, Relevant v f e u → ∀ x ∈ xs, Suitable f e u x → x.address.whenAt ≠ start e

theorem isolated_iff (v f xs u) : isolated v f xs u = true ↔ Ordered v f xs u := by
  simp only [isolated,Ordered,Bool.or_eq_true,List.all_eq_true,Bool.not_eq_true',
    Bool.eq_false_iff,qualifies_iff,directed_iff,bne_iff_ne,implication]

def protects (v : Reading) (f : File) (xs : Log) (u : Moment) (i : Nat) :=
  (pairs f).any fun e => qualifies v f e u && waiting f xs e u &&
    decide (f.paid.what.units ≤ i ∧ i < f.paid.what.units + e.1.act.what.units)

def Protected (v : Reading) (f : File) (xs : Log) (u : Moment) (i : Nat) :=
  ∃ e ∈ pairs f, Relevant v f e u ∧ Within f e i ∧ Pending f xs e u

theorem protects_iff (v f xs u i) : protects v f xs u i = true ↔ Protected v f xs u i := by
  simp only [protects,Protected,List.any_eq_true,Bool.and_eq_true,qualifies_iff,
    waiting_iff,decide_eq_true_eq,Within,and_assoc,and_left_comm,and_comm]

end Dogma.RetryPaper.Readiness.SeparateRequest
