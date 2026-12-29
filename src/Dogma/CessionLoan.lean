import Dogma.ExchangeCosts
import Dogma.LoanHistory




set_option autoImplicit false
namespace Dogma.Cession.Exchange.Bank
open Bilateral.History (DealFile atIssue Origin origin_iff)

structure Credit where
  transfer : Move
  contract : Deal
  currency : Key
  loan : DealFile
  interest : Key
  ceiling : Nat
  receipt : Item Delivery
  known : Moment
  deriving Repr, DecidableEq

def interestBond (c : Credit) (p : Bond) := {p with key:=c.interest,units:=c.ceiling}

def ids (x : File) (c : Credit) (ps : Entries) :=
  [x.m.id,c.loan.issue.uid,c.receipt.uid] ++ (c.loan.terms.toList.map Item.uid) ++ ps.map Item.uid

def attachedTo (x : File) (c : Credit) (p : Bond) (t seen : Moment) (ps : Entries) :=
  c.transfer==x.m && c.contract==x.contract &&
  denomination x==some c.currency && x.right.b.object==.money c.currency &&
  p.object==.money c.currency && p.debtor==x.m.next && p.deal != x.contract && p.deal != x.m.deal &&
  p.key != c.interest && (interestBond c p).direct c.receipt &&
  decide (c.receipt.what.units ≤ c.ceiling) && x.m.date.through x.right.terms.due &&
  x.right.terms.due.earlier c.loan.issue.time && c.loan.issue.time.earlier c.receipt.time &&
  c.receipt.time.through t && c.receipt.time.through c.known && c.known.through seen &&
  Many.distinct (ids x c ps) && x.right.b.conduct==.doAct

def money (x : File) (c : Credit) (t seen : Moment) (ps : Entries) := do
  let p ← atIssue .exactAmount c.loan t
  guard (attachedTo x c p t seen ps)
  return p

theorem money_iff (x c t seen ps p) : money x c t seen ps=some p ↔
    Origin .exactAmount c.loan t p ∧ c.transfer=x.m ∧ c.contract=x.contract ∧
    denomination x=some c.currency ∧ x.right.b.object=.money c.currency ∧
    p.object=.money c.currency ∧ p.debtor=x.m.next ∧ p.deal≠x.contract ∧ p.deal≠x.m.deal ∧
    p.key≠c.interest ∧ Qualifies (interestBond c p) c.receipt ∧
    c.receipt.what.units ≤ c.ceiling ∧ x.m.date.through x.right.terms.due=true ∧
    x.right.terms.due.earlier c.loan.issue.time=true ∧ c.loan.issue.time.earlier c.receipt.time=true ∧
    c.receipt.time.through t=true ∧ c.receipt.time.through c.known=true ∧ c.known.through seen=true ∧
    Many.Distinct (ids x c ps) ∧ x.right.b.conduct=.doAct := by
  rw [←origin_iff]
  cases h : atIssue .exactAmount c.loan t with
  | none => simp [money,h]
  | some q =>
    simp only [money,h,Option.bind_some,guard]
    by_cases w : attachedTo x c q t seen ps=true
    · simp [w]; intro eq; subst p
      simpa [attachedTo,direct_iff,Many.distinct_iff,and_assoc] using w
    · simp [w]
      intro eq; subst p
      simpa [attachedTo,direct_iff,Many.distinct_iff,and_assoc] using w

theorem notPrincipal {x c t seen ps p} (h : money x c t seen ps=some p) :
    p.direct c.receipt=false ∧ c.receipt.what.giver=x.m.next ∧
    c.receipt.what.recipient=c.loan.issue.what.giver ∧ c.loan.issue.what.recipient=x.m.next := by
  obtain ⟨o,_,_,_,_,_,a,_,_,d,j,_⟩ := (money_iff ..).mp h
  have diff : c.receipt.what.forKey≠p.key := by rw [j.2.1];exact Ne.symm d
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := o
  obtain ⟨_,_,⟨b,s,_⟩,_⟩ := j
  change c.receipt.what.forKey≠c.loan.issue.what.forKey at diff
  exact ⟨by simp [Bond.direct,diff],b.symm.trans a,s.symm,a⟩
end Dogma.Cession.Exchange.Bank
