import Dogma.ReadingSteps
set_option autoImplicit false
namespace Dogma.Repeat.Pathway
open Life Life.Ledger Mixed Revision Integrated Common

def direct (r : Step) := if r.kind=.pay .creditor then r.sum else 0
def regress (r : Step) := if r.kind=.pay .debtor then r.sum else 0
def back (r : Step) := if r.kind=.restore then r.sum else 0

def amount (f : Step → Nat) : List Step → Nat
  | [] => 0
  | r::rs => f r + amount f rs

theorem lastReceipt (xs : List FilingReview.Receipt) (r : FilingReview.Receipt)
    (f : FilingReview.Receipt → Bool) :
    FilingReview.totalPaid ((xs++[r]).filter f) =
    FilingReview.totalPaid (xs.filter f) + if f r then r.amount else 0 := by
  induction xs with
  | nil => cases a : f r <;> simp [a,FilingReview.totalPaid]
  | cons x xs ih =>
    cases a : f x <;> simp [List.filter_cons,a,FilingReview.totalPaid,ih,Nat.add_assoc]

theorem increment (h : Common.History) (r : Step) :
    (update h r).e.claim=h.e.claim ∧
    (update h r).actual.paid=h.actual.paid+(direct r+regress r) ∧
    (update h r).cash.fromCreditor=h.cash.fromCreditor+direct r ∧
    (update h r).returned=h.returned+back r := by
  cases a : r.kind with
  | pay route =>
    cases route <;>
      simp [update,a,History.cash,lastReceipt,direct,regress,back,receipt,path,
        show (Life.Ledger.Path.refund == Life.Ledger.Path.refund) = true by rfl,
        show (Life.Ledger.Path.repeatRegress == Life.Ledger.Path.refund) = false by rfl]
  | _ => simp [update,a,History.cash,direct,regress,back]

variable {b : Opening} {t : Moment} {q : Plan} {p : Rights} {x z : Book} {rs : List Step}



theorem tally (run : Fits b t q p x rs z) :
    z.h.e.claim=x.h.e.claim ∧
    z.h.actual.paid=x.h.actual.paid+(amount direct rs+amount regress rs) ∧
    z.h.cash.fromCreditor=x.h.cash.fromCreditor+amount direct rs ∧
    z.h.returned=x.h.returned+amount back rs := by
  induction run with
  | empty => simp [amount]
  | @more x y z a asList one _ ih =>
    have eq := one.2.2.2.2
    subst y
    obtain ⟨key,paid,credit,rest⟩ := increment x.h a
    simp only [next,key,paid,credit,rest] at ih
    refine ⟨ih.1,?_,?_,?_⟩ <;> simp only [amount]
    · rw [ih.2.1]; ac_rfl
    · rw [ih.2.2.1,Nat.add_assoc]
    · rw [ih.2.2.2,Nat.add_assoc]

theorem maintained (run : Fits b t q p x rs z) (safe : Safe x.h) : Safe z.h := by
  induction run with
  | empty => exact safe
  | more g _ ih => exact ih g.2.2.1

theorem balances (run : Fits b t q p x rs z) (safe : Safe x.h) :
    amount direct rs+amount regress rs ≤ x.h.e.claim.limit ∧
    amount direct rs+amount back rs ≤ x.h.e.claim.limit := by
  obtain ⟨key,paid,credit,rest⟩ := tally run
  have ⟨one,two⟩ := maintained run safe
  rw [paid,key] at one
  rw [credit,key,rest] at two
  exact ⟨Nat.le_trans (Nat.le_add_left _ _) one,by omega⟩

def Order (prior : List Nat) (m : Moment) : List Step → Prop
  | [] => True
  | a::nextSteps => a.id ∉ prior ∧ m.earlier a.atTime=true ∧ Order (a.id::prior) a.atTime nextSteps

theorem singleUse (run : Fits b t q p x rs z) : Order x.used x.last rs := by
  induction run with
  | empty => trivial
  | more g _ ih =>
    rw [g.2.2.2.2] at ih
    exact ⟨g.1.1,g.1.2.1,ih⟩



theorem onEachCut {u v : List Step} (run : Fits b t q p x (u++v) z) (safe : Safe x.h) :
    amount direct u+amount regress u ≤ x.h.e.claim.limit ∧
    amount direct u+amount back u ≤ x.h.e.claim.limit ∧ Order x.used x.last u := by
  obtain ⟨_,g,_⟩ := (divide _ _ _ _ _ _ _ _).mp run
  exact ⟨(balances g safe).1,(balances g safe).2,singleUse g⟩

end Dogma.Repeat.Pathway
