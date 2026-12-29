import Dogma.LoanInstead
import Dogma.CessionConsent

set_option autoImplicit false
namespace Dogma.Substitute.Receipt.Closing
open Cession
open Bilateral.History (DealFile)





structure Assignment where
  right : Right
  move : Move
  bargain : Bargain
  facts : Votes.Facts
  terms : Ban.Situation
  deriving Repr, DecidableEq

def distinct (s : DealFile) (f : File) (a : Assignment) :=
  s.terms.any fun c => Many.distinct
    [c.uid,s.issue.uid,f.offer.key,f.trace.receipt.uid,a.right.b.source]



def binds (b : Bond) (f : File) (a : Assignment) :=
  let e := f.trace.receipt
  let m := a.move
  f.offer.asset == .right a.right.b.key && f.offer.count == 1 &&
  a.right.b.key != b.key && a.bargain.quantity == a.right.b.units &&
  m.old == b.debtor && m.next == b.creditor && m.id == e.uid && m.date == e.time &&
  f.trace.agreement == f.offer.key && e.deal == b.deal && e.what.forKey == b.key &&
  e.what.giver == b.debtor && e.what.recipient == b.creditor &&
  e.what.object == f.offer.asset && e.what.units == f.offer.count

def Bound (b : Bond) (f : File) (a : Assignment) :=
  f.offer.asset = .right a.right.b.key ∧ f.offer.count = 1 ∧
  a.right.b.key ≠ b.key ∧ a.bargain.quantity = a.right.b.units ∧
  a.move.old = b.debtor ∧ a.move.next = b.creditor ∧
  a.move.id = f.trace.receipt.uid ∧ a.move.date = f.trace.receipt.time ∧
  f.trace.agreement = f.offer.key ∧ f.trace.receipt.deal = b.deal ∧
  f.trace.receipt.what.forKey = b.key ∧ f.trace.receipt.what.giver = b.debtor ∧
  f.trace.receipt.what.recipient = b.creditor ∧
  f.trace.receipt.what.object = f.offer.asset ∧ f.trace.receipt.what.units = f.offer.count

theorem bound_iff (b f a) : binds b f a=true ↔ Bound b f a := by
  simp [binds,Bound,and_assoc]

def authorize (a : Assignment) :=
  Votes.allowed a.right a.move a.move.date a.bargain a.facts a.terms

def pass (a : Assignment) :=
  Votes.title a.right a.move a.move.date a.bargain a.facts .prevent

def grant (s : DealFile) (b : Bond) (f : File) (a : Assignment) : Option Share :=
  if distinct s f a && binds b f a && authorize a then
    match pass a with
    | .shifted p => some p
    | _ => none
  else none

def Transferred (s : DealFile) (b : Bond) (f : File) (a : Assignment) (p : Share) :=
  (∃ c, s.terms=some c ∧ Many.Distinct
    [c.uid,s.issue.uid,f.offer.key,f.trace.receipt.uid,a.right.b.source]) ∧
  Bound b f a ∧ authorize a=true ∧
  Votes.lawfulSubject a.right a.move a.bargain.quantity a.facts=true ∧
  Votes.Permitted a.right a.move a.bargain.quantity a.facts ∧
  Change a.right ⟨a.move,.agreement a.bargain,some a.move.date⟩ a.move.date true p

theorem transfer_iff (s b f a p) : grant s b f a=some p ↔ Transferred s b f a p := by
  have j : grant s b f a=some p ↔
      distinct s f a=true ∧ binds b f a=true ∧ authorize a=true ∧ pass a=.shifted p := by
    unfold grant
    cases distinct s f a <;> cases binds b f a <;> cases authorize a <;>
      cases pass a <;> simp
  rw [j,bound_iff,pass,Votes.title_iff]
  cases h : s.terms <;> simp [Transferred,distinct,h,Option.any,Many.distinct_iff]

theorem content {s b f a p} (h : grant s b f a=some p) :
    a.right.b.creditor=b.debtor ∧ a.right.b.key≠b.key ∧
    a.right.b.debtor≠b.creditor ∧ a.right.b.debtor≠b.debtor ∧
    0 < a.right.b.units ∧ a.right.char=.ordinary ∧
    p.prior.b.units=0 ∧ p.acquired={a.right with b:={a.right.b with creditor:=b.creditor}} ∧
    p.source=f.trace.receipt.uid ∧ p.atDate=f.trace.receipt.time := by
  obtain ⟨_,⟨_,_,key,q,old,next,id,day,_⟩,_,_,_,chg⟩ := (transfer_iff ..).mp h
  obtain ⟨_,_,m,pos,k,_,_,_,sp⟩ := chg
  change Split a.right a.move (min a.right.b.units a.bargain.quantity) p at sp
  rw [q,Nat.min_self] at sp
  obtain ⟨r,w,x,y⟩ := sp
  rcases m with ⟨_,_,d,z,_,n,o⟩
  change a.right.b.debtor=a.move.debtor at d
  refine ⟨z.trans old,key,?_,?_,pos,k,?_,?_,x.trans id,y.trans day⟩
  · rw [d,←next]; exact n
  · rw [d,←old]; exact Ne.symm o
  · simp [r]
  · rw [w,next]

theorem sourceOnly {s b f a p} (h : grant s b f a=some p) (c)
    (eq : s.terms=some c) :
    Many.Distinct [c.uid,s.issue.uid,f.offer.key,f.trace.receipt.uid,a.right.b.source] := by
  obtain ⟨d,g,r⟩ := ((transfer_iff ..).mp h).1
  rw [eq] at g
  exact (Option.some.inj g).symm ▸ r

end Dogma.Substitute.Receipt.Closing
