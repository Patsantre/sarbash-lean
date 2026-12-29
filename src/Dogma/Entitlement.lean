import Dogma.PublicRepeat



set_option autoImplicit false
namespace Dogma.Repeat
open Life Life.Ledger Mixed Revision
open Revision.Integrated

variable {s : Request} {p : Policy} {z : Report} {j : EventId}



theorem single_route (ok : Integrated.evaluate s p = .ok z)
    {a b : Event} {q r : Path}
    (ha : a ∈ DerivedReturn.payments s.input.story.rules z.answer.events j q)
    (hb : b ∈ DerivedReturn.payments s.input.story.rules z.answer.events j r) : q = r := by
  have h := (Integrated.graph.mp ok).1.primary
  exact Option.some.inj ((DerivedReturn.payment_source h ha).1.symm.trans
    (DerivedReturn.payment_source h hb).1)



theorem limits_even_on_refusal {q : Policy}
    (bad : Integrated.evaluate s p = .error (.checks q z)) {l : Line}
    (hit : z.answer.principal.book.lookup j = some l) :
    z.answer.principal.book.reimbursed j .credited + (z.answer.accounts j).paid ≤ l.amount :=
  one_expense (refused_journal bad).2.1 hit




def BasisFor (s : Request) (z : Report) (j : EventId) (c : Claim) : Prop :=
  ∃ l b, z.answer.principal.book.lookup j = some l ∧
    candidate z.answer.principal j .repeatRegress = .ok b ∧
    s.input.evidence.status l.event .repeatRegress = .supported ∧
    z.answer.choice j = some .repeatRegress ∧
    c = {b with recovered := (z.answer.accounts j).paid}

theorem basis_iff (ok : Integrated.evaluate s p = .ok z) (j : EventId) (c : Claim) :
    (∃ t, (z.query j).regress.regress.finding = .title c t) ↔ BasisFor s z j c :=
  FilingReview.title_iff (Integrated.graph.mp ok).1.primary



def Cause (v : FilingReview.Report) (reading : FilingReview.Reading) (limit n : Money) :
    Prop :=
  match reading with
  | .filing1239 => n = limit ∧
      ∃ r ∈ v.documents, r.valid .checkBalance = true ∧ r.filing.amount = limit
  | .receipt1238 => n = limit ∧ 0 < v.received ∧ v.received = limit
  | .firstReceipt => 0 < v.received ∧ n = limit
  | .proportional => 0 < v.received ∧ n = v.received
  | .fullReceipt => 0 < v.received ∧ v.received = limit ∧ n = limit

theorem by_reading (v : FilingReview.Report) (r : FilingReview.Reading)
    (d k n : Nat) :
    v.effect .checkBalance r = .accrued d k n ↔
      ∃ c t, v.regress.finding = .title c t ∧ d = c.debtor ∧ k = v.creditor ∧
        Cause v r c.limit n := by
  cases r with
  | filing1239 => exact FilingReview.filing_iff
  | receipt1238 => exact FilingReview.receipt_iff
  | _ =>
    cases h : v.regress.finding <;>
      simp [FilingReview.Report.effect,h,Cause] <;>
      split <;> simp_all [eq_comm, Nat.pos_iff_ne_zero, and_comm, and_left_comm, and_assoc]

theorem public_accrual_iff (ok : Integrated.evaluate s p = .ok z) (j : EventId)
    (r : FilingReview.Reading) (d k n : Nat) :
    (z.query j).regress.effect .checkBalance r = .accrued d k n ↔
    ∃ c, BasisFor s z j c ∧ d = c.debtor ∧ k = z.answer.principal.h.terms.creditor ∧
      Cause (z.query j).regress r c.limit n := by
  rw [by_reading]
  constructor
  · rintro ⟨c,t,h,hd,hk,ha⟩
    exact ⟨c,(basis_iff ok j c).mp ⟨t,h⟩,hd,hk,ha⟩
  · rintro ⟨c,b,hd,hk,ha⟩
    obtain ⟨t,h⟩ := (basis_iff ok j c).mpr b
    exact ⟨c,t,h,hd,hk,ha⟩




theorem debtor_balance_iff (ok : Integrated.evaluate s p = .ok z)
    {g : DerivedReturn.Ground} (full : (z.query j).balance.basis = .ok g) (n : Nat) :
    (z.query j).balance.dueToDebtor = some n ↔
    (z.query j).balance.returned + n = g.face := by
  obtain ⟨_,_,m,bal,paid⟩ := accrued (Integrated.graph.mp ok).1 full
  rw [bal,Option.some.injEq, ← paid, Nat.add_left_cancel_iff, eq_comm]



theorem discriminating {v : FilingReview.Report} {c : Claim} {t : E.Enforcement}
    (title : v.regress.finding = .title c t)
    (filing : v.fullFiling .checkBalance c.limit = true)
    (pos : v.received > 0) (lt : v.received < c.limit) :
    v.effect .checkBalance .receipt1238 ≠ v.effect .checkBalance .fullReceipt ∧
    v.effect .checkBalance .proportional ≠ v.effect .checkBalance .firstReceipt ∧
    v.effect .checkBalance .filing1239 = v.effect .checkBalance .firstReceipt := by
  obtain ⟨a,b,f,prop,full⟩ := FilingReview.partial_readings title filing pos lt
  rw [a,b,f,prop,full]
  simp [Nat.ne_of_lt lt]

end Dogma.Repeat
