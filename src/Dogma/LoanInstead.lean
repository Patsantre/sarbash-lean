import Dogma.ActualReceipt
import Dogma.LoanHistory




set_option autoImplicit false
namespace Dogma.Substitute.Receipt.Loan
open Bilateral.History (DealFile atIssue)

def separate (s : DealFile) (f : File) :=
  s.terms.any (fun c => Many.distinct [c.uid,s.issue.uid,f.offer.key,f.trace.receipt.uid]) &&
    s.issue.time.earlier f.offer.atTime &&
    f.offer.atTime.through f.trace.dispatched.time

def check (s : DealFile) (f : File) (t : Moment) : Option (Bond × Bool) := do
  let b ← atIssue .exactAmount s f.offer.atTime
  if separate s f && s.issue.time.through t then
    let result ← read b f t
    return (b,result)
  else none

theorem output (s f t b flag) : check s f t=some (b,flag) ↔
    Bilateral.History.Origin .exactAmount s f.offer.atTime b ∧ separate s f=true ∧
    s.issue.time.through t=true ∧ read b f t=some flag := by
  rw [← Bilateral.History.origin_iff]
  simp only [check,bind,Option.bind_eq_some,pure]
  cases e : separate s f <;> cases k : s.issue.time.through t <;>
    simp [e,k,Option.bind_eq_some,and_assoc]

theorem chronology {s f t b} (success : check s f t=some (b,true)) :
    ∃ c, s.terms=some c ∧
      Many.Distinct [c.uid,s.issue.uid,f.offer.key,f.trace.receipt.uid] ∧
      s.issue.time.earlier f.offer.atTime=true ∧
      f.offer.atTime.through f.trace.dispatched.time=true ∧
      f.trace.dispatched.time.through f.trace.receipt.time=true ∧
      f.trace.receipt.time.through t=true ∧
      b.debtor=s.issue.what.recipient ∧ b.creditor=s.issue.what.giver ∧
      b.units=s.issue.what.units ∧ b.source=s.issue.uid ∧
      f.trace.receipt.what.giver=b.debtor ∧ f.trace.receipt.what.recipient=b.creditor := by
  obtain ⟨⟨c,z,_,_,_,_,_,_,_,_,_,_,_,eq⟩,j,_,r⟩ := (output ..).mp success
  simp only [separate,z,Option.any,Bool.and_eq_true,Many.distinct_iff] at j
  obtain ⟨_,_,time,g,k,_⟩ := original r
  have endAt := (firstMoment r t).mp r
  refine ⟨c,z,j.1.1,j.1.2,j.2,time,endAt,?_,?_,?_,?_,g,k⟩ <;> rw [eq]

theorem exactMoment {s f t b} (success : check s f t=some (b,true)) (u : Moment) :
    check s f u=some (b,true) ↔ f.trace.receipt.time.through u=true := by
  obtain ⟨o,g,_,h⟩ := (output ..).mp success
  obtain ⟨_,_,_,a,b1,c,_⟩ := chronology success
  rw [output,firstMoment h]
  refine ⟨fun z => z.2.2.2,fun r => ⟨o,g,?_,r⟩⟩
  simp only [Moment.through_iff,Moment.before_iff] at a b1 c r ⊢
  omega

end Dogma.Substitute.Receipt.Loan
