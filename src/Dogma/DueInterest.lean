import Dogma.MovedAccrualDefence
import Dogma.CreditorInterest
set_option autoImplicit false
namespace Dogma.Cession.MovedAccrual.DueInterest
open InterestShare





inductive Reading where | afterDue | includingDue
  deriving Repr, DecidableEq

def constrained (d : Defence.Delay) (t : Moment) :=
  d.money && d.required && d.notPossibleWithout && d.readyOtherwise &&
    d.missingSince.through t && !(d.stops.any (·.through t))

def Forced (d : Defence.Delay) (t : Moment) :=
  d.money=true ∧ d.required=true ∧ d.notPossibleWithout=true ∧ d.readyOtherwise=true ∧
  d.missingSince.through t=true ∧ ∀ k, d.stops=some k → k.through t=false

theorem constrained_iff (d t) : constrained d t = true ↔ Forced d t := by
  cases e : d.stops <;> simp [constrained,Forced,e,Option.any,and_assoc]

open Redress Redress.Delay
theorem calendar (c : Calendar) (g : Span) (n : Nat) (t : Moment)
    (hg : c.barriers = [g]) (a : affects c.debt n g = true) (o : openAt c n t = true) :
    constrained (ForcedUse.former c g) t = true ↔
      ForcedUse.free .impossible c n t = true := by
  have tie : g.finish.through t=false ↔ t.earlier g.finish=true := by
    rw [← Bool.not_eq_true]
    simp only [Moment.through_iff,Moment.before_iff]; omega
  simp [constrained,ForcedUse.former,ForcedUse.free,creditor,prevents,hg,a,o,tie,
    Option.any,ongoing,and_assoc,and_left_comm,and_comm]

def boundary (v : Reading) (x : Loan) (h : Hearing) (t : Moment) :=
  v == .includingDue && x.file.original.terms.due == t &&
    responsible x.file (question h t .interest) .sold &&
    constrained (Defence.obstacle x.file.original h.obstacle) t

def Boundary (v : Reading) (x : Loan) (h : Hearing) (t : Moment) :=
  v = .includingDue ∧ x.file.original.terms.due=t ∧
  OnSide x.file (question h t .interest) .sold ∧
  Forced (Defence.obstacle x.file.original h.obstacle) t

theorem boundary_iff (v x h t) : boundary v x h t = true ↔ Boundary v x h t := by
  simp only [boundary,Boundary,Bool.and_eq_true,beq_iff_eq,responsible_iff,constrained_iff,and_assoc]

theorem timely {v x h t} (u : Boundary v x h t) :
    ¬Barrier x h t ∧ ∀ n, ¬Breach x h t n := by
  have k : x.file.original.terms.due.earlier t ≠ true := by
    rw [u.2.1];simp [Moment.before_iff]
  exact ⟨fun a => k a.2.2.2.1,fun _ b => k b.2.1⟩

def accepted (x : Loan) (h : Hearing) (t : Moment) (a : Answer) :=
  mayPlead x.file a.share (clauses x) (question h t .interest) .sold



def released (x : Loan) (h : Hearing) (t : Moment) (a : Answer) : Panel :=
  let m := x.file.move
  let l := issue m x.price .creditInterest m.debtor 0
  let b := basis m l a.thenBase.total
  let account := {a with elapsed:=0,excluded:=⟨0,0⟩,disputed:=b,exempted:=b,
                         objection:=if accepted x h t a then b else ⟨0,0⟩}
  ⟨account,l,issue m x.liability x.remedy.kind m.debtor 0,
    issue m x.security .guaranty x.guarantor 0⟩

def relieve (x : Loan) (h : Hearing) (t : Moment) : Option Panel := do
  guard (check x && x.issued.through t)
  let a ← InterestShare.evaluate x.file (clauses x) (question h t .interest)
  guard (a.share.prior.b.units == 0)
  return released x h t a

def Relief (x : Loan) (h : Hearing) (t : Moment) (z : Panel) :=
  Qualified x ∧ x.issued.through t=true ∧
  ∃ a, PermittedAnswer x.file (clauses x) (question h t .interest) a ∧
    a.share.prior.b.units=0 ∧ released x h t a = z

theorem relieve_iff (x h t z) : relieve x h t = some z ↔ Relief x h t z := by
  simp [relieve,Relief,guard,Option.bind_eq_some,check_iff,InterestShare.evaluate_iff,and_assoc]

def compute (v : Reading) (x : Loan) (h : Hearing) (t : Moment) :=
  if boundary v x h t then relieve x h t else inspectAt x h t

def Valid (v : Reading) (x : Loan) (h : Hearing) (t : Moment) (z : Panel) :=
  (Boundary v x h t ∧ Relief x h t z) ∨ (¬Boundary v x h t ∧ Slice x h t z)

theorem compute_iff (v x h t z) : compute v x h t = some z ↔ Valid v x h t z := by
  by_cases b : Boundary v x h t
  · simp [compute,Valid,b,boundary_iff,relieve_iff]
  simp [compute,Valid,b,boundary_iff,inspect_iff]

end Dogma.Cession.MovedAccrual.DueInterest
