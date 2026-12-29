import Dogma.InterestClosing



set_option autoImplicit false
namespace Dogma.Overdue.Period.Closing
inductive Status where
  | invalid
  | uncertain
  | openDebt
  | closed (e : Item Delivery)
  deriving Repr, DecidableEq

def status (c : Case) :=
  if ready c then
    match find c with
    | none => if c.asOf.day≤c.book.complete then Status.openDebt else .uncertain
    | some e => if e.time.day≤c.book.complete then .closed e else .uncertain
  else .invalid

theorem firstPayment (c e) :
    status c=.closed e ↔ find c=some e ∧ e.time.day≤c.book.complete := by
  cases h : find c with
  | none =>
    simp [status,h]
    (repeat' split) <;> simp
  | some x =>
    have r := (paidBy _ _ h).1
    by_cases k : x.time.day≤c.book.complete
    · simp [status,h,r,k]
      intro a
      rwa [← a]
    simp [status,h,r,k]
    rintro rfl
    omega

theorem unpaid (c) : status c=.openDebt ↔
    ready c=true ∧ c.asOf.day≤c.book.complete ∧
    volume c.book.reason.debt c.asOf c.book.payments<c.book.reason.debt.units := by
  have m := completed c
  cases v : ready c <;> cases h : find c <;> simp [status,v,h] at m ⊢
  all_goals (repeat' split) <;> simp_all <;> omega

theorem details (c e) (h : status c=.closed e) :
    e.time.day≤c.book.complete ∧ e.time.through c.asOf=true ∧
      Qualifies c.book.reason.debt e ∧ last c.book e.time ∧
      before c.book.reason.debt e.time c.book.payments<c.book.reason.debt.units := by
  obtain ⟨u,a⟩ := (firstPayment ..).mp h
  obtain ⟨_,_,b,v,k,q⟩ := paidBy _ _ u
  exact ⟨a,b,v,q,k⟩

theorem stable (b s d xs e) (h : scan b s d xs=some e) (ys : List (Item Delivery)) :
    scan b s d (xs++ys)=some e := by
  induction xs generalizing d with
  | nil => cases h
  | cons x rest ih =>
    rw [List.cons_append,scan]
    rw [scan] at h
    split at h
    · next z => rw [if_pos z,h]
    · next z => rw [if_neg z]; exact ih _ h

theorem laterRecords (c e) (h : status c=.closed e) (ys : List (Item Delivery))
    (k : ready {c with book:={c.book with payments:=c.book.payments++ys}}=true) :
    status {c with book:={c.book with payments:=c.book.payments++ys}}=.closed e := by
  obtain ⟨m,u⟩ := (firstPayment ..).mp h
  rw [firstPayment]
  exact ⟨by rw [find,if_pos k]; exact stable _ _ _ _ _ ((Defects.if_result ..).mp m).2 ys,u⟩
end Dogma.Overdue.Period.Closing
