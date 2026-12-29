import Sarbash


set_option autoImplicit false
namespace Revision.PlanCheck
open Life Life.Ledger Mixed



structure Issue where
  payment : EventId
  source : EventId
  path : Path
  amount : Money
  reason : E.Status
  deriving Repr, DecidableEq



def inspect (z : Answer) (l : Line) : Option Issue :=
  match l.flow with
  | .reimbursement j q _ _ =>
    if q.pool = .credited then
      match z.principal.book.lookup j with
      | none => none
      | some src =>
        let s := E.status (E.onIssue z.evidence.facts src.event) q
        if s = .supported then none else some ⟨l.event.id, j, q, l.amount, s⟩
    else none
  | _ => none




def diagnose (z : Answer) : List Issue :=
  z.principal.book.entries.filterMap (inspect z)

inductive Mode where
  | journal
  | requirePlan
  deriving Repr, DecidableEq

structure Report where
  answer : Answer
  issues : List Issue


def check (mode : Mode) (z : Answer) : Except (List Issue) Report :=
  let xs := diagnose z
  match mode, xs with
  | .requirePlan, _ :: _ => .error xs
  | _, _ => .ok ⟨z, xs⟩

inductive Failure where
  | initial (err : Revision.Error)
  | unsupported (issues : List Issue)
  deriving Repr


def run (mode : Mode) (i : Input) : Except Failure Report :=
  match Revision.evaluate i with
  | .error e => .error (.initial e)
  | .ok z => (check mode z).mapError Failure.unsupported

end Revision.PlanCheck
