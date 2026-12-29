import Sarbash


set_option autoImplicit false
namespace Revision
open Life Life.Ledger Mixed

structure Filing where
  source : EventId
  day : Day
  order : Nat
  byWhom : Person
  against : Person
  amount : Money
  deriving Repr, DecidableEq



structure Second where
  holder : Person
  against : Person
  atFiling : Option Bool
  afterPayment : Bool
  paidToSurety : Money
  deriving Repr, DecidableEq

inductive Next where
  | unconfirmed (why : E.Finding)
  | invalidFiling
  | compare (v : Second)
  deriving Repr, DecidableEq

def Filing.valid (f : Filing) (e : Event) (c : Claim) : Bool :=
  f.source == c.source && f.byWhom == c.holder && f.against == c.debtor &&
  (e.day < f.day || (e.day == f.day && e.order < f.order)) &&
  0 < f.amount && f.amount ≤ c.limit

def second (creditor : Person) (c : Claim) (filed : Bool) : Second :=
  let paid := decide (0 < c.recovered)
  ⟨c.debtor,creditor,if paid || filed then some true else none,paid,c.recovered⟩

def Answer.followUp (a : Answer) (id : EventId) (filing : Option Filing := none) : Next :=
  let z := a.principal
  let reg := a.review id .repeatRegress
  match reg, z.book.lookup id with
  | .title c _, some source =>
    match filing with
    | some f =>
      if f.day > z.h.asOf then .compare (second z.h.terms.creditor c false)
      else if f.valid source.event c then .compare (second z.h.terms.creditor c true)
      else .invalidFiling
    | none => .compare (second z.h.terms.creditor c false)
  | _, _ => .unconfirmed reg

theorem second_stage (k : Person) (c : Claim) (filed : Bool) :
    ((second k c filed).afterPayment = true ↔ 0 < c.recovered) ∧
    ((second k c filed).atFiling = some true ↔ 0 < c.recovered ∨ filed = true) ∧
    (second k c filed).paidToSurety = c.recovered := by
  cases filed <;> simp [second,Nat.pos_iff_ne_zero]

end Revision
