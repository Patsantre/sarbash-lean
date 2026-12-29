import Dogma.Bilateral
import Dogma.ReceiptDuty



set_option autoImplicit false
namespace Dogma.Bilateral.History
open Receipt

inductive Extent where
  | exactAmount
  | permittedPart
  deriving Repr, DecidableEq


structure DealFile where
  terms : Option (Item LoanTerms)
  key : Key
  issue : Item Delivery
  deriving Repr, DecidableEq

def limit (p : Extent) (actual authorized : Nat) :=
  actual == authorized || (p == .permittedPart && decide (actual ≤ authorized))

def atIssue (p : Extent) (s : DealFile) (cut : Moment) : Option Bond := do
  let c ← s.terms
  let e := s.issue
  if c.deal == e.deal && c.what.lender == e.what.giver &&
      c.what.borrower == e.what.recipient && limit p e.what.units c.what.authorized &&
      c.time.through e.time && c.uid != e.uid && s.key == e.what.forKey &&
      e.time.through cut then loan e c.what.currency else none

def Origin (p : Extent) (s : DealFile) (cut : Moment) (b : Bond) :=
  let e := s.issue
  ∃ c, s.terms = some c ∧ c.deal = e.deal ∧ c.what.lender = e.what.giver ∧
    c.what.borrower = e.what.recipient ∧
    (e.what.units = c.what.authorized ∨
      p = .permittedPart ∧ e.what.units ≤ c.what.authorized) ∧
    c.time.through e.time = true ∧ c.uid ≠ e.uid ∧ s.key = e.what.forKey ∧
    e.time.through cut = true ∧ e.what.object = .money c.what.currency ∧
    e.what.giver ≠ e.what.recipient ∧ 0 < e.what.units ∧
    b = ⟨e.what.forKey,e.deal,e.uid,.agreement,e.what.recipient,e.what.giver,
        .doAct,e.what.object,e.what.units⟩

theorem origin_iff (p s cut b) : atIssue p s cut = some b ↔ Origin p s cut b := by
  have law (q : Bool) (z : Option Bond) :
      (if q then z else none) = some b ↔ q = true ∧ z = some b := by
    cases q <;> simp
  simp only [atIssue,Origin,bind,Option.bind_eq_some,law,loan_iff]
  simp [limit,and_assoc]

theorem exact_iff (s cut b) :
    atIssue .exactAmount s cut = some b ↔
      realLoan s.terms s.issue = some b ∧ s.key = s.issue.what.forKey ∧
      s.issue.time.through cut = true := by
  rw [origin_iff,real_iff]
  simp only [Origin,loan_iff]
  constructor
  · rintro ⟨c,t,d,l,r,q,a,f,k,u,z⟩
    simp at q
    exact ⟨⟨c,t,d,l,r,q.symm,a,f,z⟩,k,u⟩
  · rintro ⟨⟨c,t,d,l,r,q,a,f,z⟩,k,u⟩
    exact ⟨c,t,d,l,r,.inl q.symm,a,f,k,u,z⟩

theorem principal (p s cut b) (h : atIssue p s cut = some b) :
    b.answer = ⟨s.issue.what.giver,s.issue.what.recipient,.doAct,s.issue.what.object,
      s.issue.what.units⟩ ∧ b.debtor ≠ b.creditor ∧ 0 < b.units := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,d,n,rfl⟩ := (origin_iff ..).mp h
  exact ⟨rfl,Ne.symm d,n⟩

structure History where
  file : DealFile
  prior : List (Item Delivery)
  payment : Item Delivery
  cut : Moment
  deriving Repr, DecidableEq

def steps (h : History) := h.prior ++ [h.payment]

def inOrder (h : History) (b : Bond) :=
  Trace.ordered (h.file.issue :: steps h) &&
  (steps h).all fun e => b.direct e && e.time.through h.cut &&
    h.file.terms.all (fun c => c.uid != e.uid)

def Timeline (h : History) (b : Bond) :=
  Trace.Admissible (h.file.issue :: steps h) ∧
    ∀ e ∈ steps h, Qualifies b e ∧ e.time.through h.cut = true ∧
      ∀ c, h.file.terms = some c → c.uid ≠ e.uid

theorem timeline_iff (h b) : inOrder h b = true ↔ Timeline h b := by
  simp only [inOrder,Timeline,Bool.and_eq_true,Trace.ordered_iff,List.all_eq_true,direct_iff]
  cases h.file.terms <;> simp [Option.all,and_assoc]

structure AccountAt where
  base : Bond
  prior : Account
  after : Account
  deriving Repr, DecidableEq

def inspect (p : Extent) (h : History) : Option AccountAt := do
  let b ← atIssue p h.file h.cut
  let a := balance b h.cut h.prior
  if inOrder h b && decide (h.payment.what.units ≤ a.openAmount)
    then some ⟨b,a,balance b h.cut (steps h)⟩ else none

def Linked (p : Extent) (h : History) (r : AccountAt) :=
  Origin p h.file h.cut r.base ∧ Timeline h r.base ∧
    (∃ n, Received r.base h.cut h.prior n ∧ Balances r.base.units n r.prior) ∧
    h.payment.what.units ≤ r.prior.openAmount ∧
    ∃ n, Received r.base h.cut (steps h) n ∧ Balances r.base.units n r.after

theorem inspect_iff (p h r) : inspect p h = some r ↔ Linked p h r := by
  have law (q : Bool) (y : AccountAt) :
      (if q then some y else none) = some r ↔ q = true ∧ y = r := by
    cases q <;> simp
  simp only [inspect,Linked,bind,Option.bind_eq_some,law,← origin_iff,
    ← balance_iff, Bool.and_eq_true,timeline_iff,decide_eq_true_eq]
  constructor
  · rintro ⟨b,g,⟨k,n⟩,rfl⟩
    exact ⟨g,k,rfl,n,rfl⟩
  · rintro ⟨g,k,f,n,a⟩
    exact ⟨r.base,g,⟨k,f.symm ▸ n⟩,by rw [f,a]⟩

theorem includesLast (h : History) : h.payment ∈ steps h := by
  unfold steps
  induction h.prior with
  | nil => exact .head _
  | cons _ _ ih => exact .tail _ ih

theorem afterIssue (p h r) (ok : inspect p h = some r) :
    h.file.issue.time.earlier h.payment.time = true ∧
      h.payment.time.through h.cut = true ∧ h.file.issue.uid ≠ h.payment.uid := by
  have k := ((inspect_iff ..).mp ok).2.1
  have m : h.payment ∈ steps h := includesLast h
  obtain ⟨g,j⟩ := k
  cases g with
  | cons _ _ _ sep =>
    exact ⟨(Moment.before_iff ..).mpr (sep _ m).2,(j _ m).2.1,(sep _ m).1⟩

theorem volume_last (b t xs e) (k : Qualifies b e) (a : e.time.through t = true) :
    volume b t (xs ++ [e]) = volume b t xs + e.what.units := by
  induction xs with
  | nil => simp [volume,direct_iff,k,a]
  | cons x xs ih =>
    rw [List.cons_append,volume,ih,volume,Nat.add_assoc]

theorem reduced (p h r) (ok : inspect p h = some r) :
    r.after.openAmount + h.payment.what.units = r.prior.openAmount ∧
    r.after.credited = r.prior.credited + h.payment.what.units ∧
    r.after.extra = 0 ∧ r.prior.extra = 0 := by
  have k := (inspect_iff ..).mp ok
  simp only [Linked,← balance_iff] at k
  obtain ⟨_,⟨_,g⟩,f,n,j⟩ := k
  obtain ⟨pr,tt,_⟩ := g h.payment (includesLast h)
  rw [← f] at n
  rw [← f,← j]
  simp only [balance,steps,volume_last r.base _ _ _ pr tt,settle] at *
  have pos := pr.2.2.2
  omega

end Dogma.Bilateral.History
