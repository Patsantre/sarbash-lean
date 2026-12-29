import EqDPaid
import EqDInside
set_option autoImplicit false
namespace Compare.D
open Life Life.Model Life.Ledger
open Obligations.DebtAssumption
open Obligations.Surety (Moment)
set_option maxHeartbeats 500000



structure View where
  debt : Nat
  nominal : Nat
  creditor : Nat
  balance : Nat
  excess : Nat
  originated : Moment
  right : Claim
  action : Duty

inductive FindingD where
  | oldError (e : Problem)
  | modelError (e : Model.Error)
  | gap (g : Gap)
  | lacksOrigin
  | answer (v : View)

def oldView (f : Dossier) (q : Path) : FindingD :=
  match f.atTime cut cut, f.inside cut cut (fun _ n => n), f.journal with
  | .error e, _, _ | _, .error e, _ => .oldError e
  | .ok (s,_), .ok t, src :: _ =>
    let c := f.debt.claim
    .answer ⟨c.id,c.quantity,c.creditor,s.account.remaining,s.excess,src.time,
      ⟨src.id,q,f.agreement.ref.incoming,c.debtor,t.balance.transferred,t.balance.reimbursed⟩,
      t.subrogation⟩
  | _,_,[] => .lacksOrigin

def fromZ (id : Nat) (q : Path) (v : Except Model.Error Answer) : FindingD :=
  match v with
  | .error e => .modelError e
  | .ok a => match a.review id q, a.book.lookup id with
    | .error g, _ => .gap g
    | .ok c, some l => .answer ⟨l.event.debt,a.h.terms.principal,a.h.terms.creditor,
        a.book.remaining,a.book.excess,stamp l.event,c,duty c.debtor c.holder c.due⟩
    | _,none => .lacksOrigin

def targetN (n x r : Nat) : View :=
  ⟨7,n,1,n-x,0,stamp (outlay x),⟨3,move x,3,2,x,r⟩,duty 2 3 (x-r)⟩

theorem nViews (n x : Nat) (pos : 0 < x) (le : x ≤ n) :
    oldView (fileN n x) (move x) = .answer (targetN n x 0) ∧
    fromZ 3 (move x) (Model.evaluate (caseN n x)) = .answer (targetN n x 0) := by
  constructor
  · simp only [oldView,(oldRun n x pos le).1,(withTitle n x pos le).1,
      show (fileN n x).journal = [outRow x] from rfl,(oldFigures n x le).1]
    rfl
  rw [nSuccess n x pos]
  have h : (nAnswer n x).review 3 (move x) = .ok ⟨3,move x,3,2,x,0⟩ :=
    nPartial n x x pos le (Nat.le_refl x)
  have lookup : (nAnswer n x).book.lookup 3 = some (cashLine n x) := rfl
  have ex : (nAnswer n x).book.excess = 0 :=
    (nFigures n x).2.2.2.1.trans (Nat.sub_eq_zero_of_le le)
  simp only [fromZ,h,lookup,ex]
  rfl

theorem paidViews (n x r : Nat) (pos : 0 < x) (le : x ≤ n) (rp : 0 < r) (within : r ≤ x) :
    oldView (fileN n x [repay r]) (move x) = .answer (targetN n x r) ∧
    fromZ 3 (move x) (Model.evaluate (withN n x r)) = .answer (targetN n x r) := by
  constructor
  · simp only [oldView,(oldRun n x pos le).2 r,(withTitle n x pos le).2 r within,
      show (fileN n x [repay r]).journal = [outRow x,payRow r] from rfl,(oldFigures n x le).1]
    rfl
  rw [paidResult n x r pos le rp,if_pos within]
  have lookup : (paidAnswer n x r).book.lookup 3 = some (cashLine n x) := rfl
  have ex : (paidAnswer n x r).book.excess = 0 := by
    have h := payStep n x r pos le rp
    rw [if_pos within] at h
    exact (postedSeparately h (show (repay r).fact = .paid 2 3 2 r from rfl)
       (orderedRepayment n x r pos le)).2.2.1.trans
       ((nFigures n x).2.2.2.1.trans (Nat.sub_eq_zero_of_le le))
  simp only [fromZ,paidReview n x r pos le within,lookup,ex]
  rfl


def oldN (n x r : Nat) := if r = 0 then fileN n x else fileN n x [repay r]
def inputN (n x r : Nat) := if r = 0 then caseN n x else withN n x r

theorem statutory (n x r : Nat) (pos : 0 < x) (le : x ≤ n) (within : r ≤ x) :
    oldView (oldN n x r) (move x) = fromZ 3 (move x) (Model.evaluate (inputN n x r)) ∧
    oldView (oldN n x r) (move x) = .answer (targetN n x r) ∧
    (targetN n x r).balance + (targetN n x r).right.due + r = n := by
  have obs : oldView (oldN n x r) (move x) = .answer (targetN n x r) ∧
      fromZ 3 (move x) (Model.evaluate (inputN n x r)) = .answer (targetN n x r) := by
    by_cases zero : r = 0
    · subst r; exact nViews n x pos le
    simp only [oldN,inputN,zero,↓reduceIte]
    exact paidViews n x r pos le (Nat.pos_of_ne_zero zero) within
  exact ⟨obs.1.trans obs.2.symm,obs.1,by change n-x+(x-r)+r = n; omega⟩

theorem overrun (n x r : Nat) (pos : 0 < x) (le : x ≤ n) (extra : x < r) :
    (fileN n x [repay r]).internalAt cut cut = .error .internalAccount ∧
    (fileN n x [repay r]).atTime cut cut = .ok (booked n x,joint) ∧
    Model.evaluate (withN n x r) = .error (.money (.recoveryOverrun 4 3 r x)) := by
  exact ⟨((oldInternal n x pos le).2 r).trans (if_neg (by omega)),
    (oldRun n x pos le).2 r,(paidResult n x r pos le (by omega)).trans (if_neg (by omega))⟩

theorem allocationBoundary (n x k : Nat) (pos : 0 < x) (le : x ≤ n) (bound : k ≤ x) :
    (fileN n x).internalAt cut cut = .ok (acc x 0) ∧
    Model.evaluate (caseN n x) = .ok (nAnswer n x) ∧
    (nAnswer n x).review 3 (move k) = .ok ⟨3,move k,3,2,k,0⟩ ∧
    ((acc x 0).remaining = (Claim.mk 3 (move k) 3 2 k 0).due ↔ k = x) := by
  exact ⟨(oldInternal n x pos le).1,nSuccess n x pos,nPartial n x k pos le bound,
    by change x-0 = k-0 ↔ k=x; omega⟩

end Compare.D
