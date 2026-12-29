import Dogma.MovedReceipts


set_option autoImplicit false
namespace Dogma.Cession.MovedAccrual.Funds
open InterestShare (record)

def start (r : Result) : Balance :=
  ⟨r.period.account.now.total,r.period.cover.units⟩

theorem safe {x h r} (hr : atFiling x h = some r) :
    (start r).cover ≤ (start r).due ∧ (start r).cover ≤ x.cap := by
  obtain ⟨a,w⟩ := (filing_iff ..).mp hr
  rw [start,w.symm]
  exact a.2.1.thresholds.2.2.2

def debtor (r : Result) := {r.acquired.b with units := (start r).due}

def surety (r : Result) :=
  {r.acquired.b with
   key := r.period.cover.key, debtor := r.period.cover.payer,
   creditor := r.period.cover.holder, units := r.period.cover.units}

def visible (h : Hearing) (ys : List (Item Delivery)) :=
  ys.filter fun e => e.time.through h.asOf

def valid (x : Loan) (h : Hearing) (r : Result) (es : List (Item Delivery)) :=
  r.period.cover.holder == r.acquired.b.creditor &&
  r.period.cover.payer == x.guarantor && r.acquired.b.debtor != x.guarantor &&
  ((record x.file).all fun e => e.time.through h.submitted) &&
  EventKeys.disjoint (record x.file) es && Trace.ordered es &&
  es.all fun e => h.submitted.earlier e.time &&
    ((debtor r).direct e || (surety r).direct e)

def Entries (x : Loan) (h : Hearing) (r : Result) (es : List (Item Delivery)) :=
  r.period.cover.holder = r.acquired.b.creditor ∧
  r.period.cover.payer = x.guarantor ∧ r.acquired.b.debtor ≠ x.guarantor ∧
  (∀ e ∈ record x.file, e.time.through h.submitted = true) ∧
  (∀ e ∈ record x.file, ∀ y ∈ es, e.uid ≠ y.uid) ∧ Trace.Admissible es ∧
  ∀ e ∈ es, h.submitted.earlier e.time = true ∧
    (Qualifies (debtor r) e ∨ Qualifies (surety r) e)

theorem valid_iff (x h r es) : valid x h r es = true ↔ Entries x h r es := by
  simp only [valid,Entries,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,List.all_eq_true,
    EventKeys.disjoint_iff,Trace.ordered_iff,Bool.or_eq_true,direct_iff,and_assoc]

theorem ownParty {x h r es} (a : Entries x h r es) (e) (m : e ∈ es) :
    (e.what.giver = x.guarantor ↔ Qualifies (surety r) e) ∧
    (e.what.giver ≠ x.guarantor ↔ Qualifies (debtor r) e) := by
  have z : Qualifies (surety r) e → e.what.giver = x.guarantor :=
    fun q => q.2.2.1.1.symm.trans a.2.1
  have y : Qualifies (debtor r) e → e.what.giver ≠ x.guarantor :=
    fun q g => a.2.2.1 (q.2.2.1.1.trans g)
  rcases (a.2.2.2.2.2.2 e m).2 with d | s
  · exact ⟨⟨fun k => (y d k).elim,z⟩,⟨fun _ => d,y⟩⟩
  exact ⟨⟨fun _ => s,z⟩,⟨fun k => (k (z s)).elim,y⟩⟩

def read (x : Loan) (h : Hearing) (ys : List (Item Delivery)) := do
  let r ← atFiling x h
  let es := visible h ys
  if valid x h r es then some (r,applyAll x.guarantor (start r) es) else none

theorem read_iff (x h ys r ls z) : read x h ys = some (r,ls,z) ↔
    Allowed x h h.submitted r ∧ r.period.account.thenBase = r.period.account.now ∧
      Entries x h r (visible h ys) ∧ Posted x.guarantor (start r) (visible h ys) ls z := by
  simp only [read,bind,Option.bind_eq_some]
  constructor
  · rintro ⟨s,m,a⟩
    split at a
    · next g =>
      obtain ⟨rfl,p⟩ := Prod.mk.inj (Option.some.inj a)
      obtain ⟨af,d⟩ := (filing_iff ..).mp m
      exact ⟨af,d,(valid_iff ..).mp g,(tape_iff _ _ _ _ _ (safe m).1).mp p⟩
    · contradiction
  rintro ⟨a,d,v,l⟩
  have w := (filing_iff ..).mpr ⟨a,d⟩
  refine ⟨r,w,?_⟩
  rw [if_pos ((valid_iff ..).mpr v),(tape_iff _ _ _ _ _ (safe w).1).mpr l]

theorem once {x h ys r ls z} (ok : read x h ys = some (r,ls,z)) :
    ls.map Line.payment = visible h ys ∧
    r.period.account.now.paid + sum Line.used ls + z.due = x.file.original.b.units ∧
    sum sure ls + z.cover ≤ x.cap ∧
    sum Line.used ls + sum Line.excess ls = sum (fun e => e.what.units) (visible h ys) ∧
    (z.due = 0 → z.cover = 0) := by
  obtain ⟨a,d,_,u⟩ := (read_iff ..).mp ok
  obtain ⟨b,c⟩ := safe ((filing_iff ..).mpr ⟨a,d⟩)
  obtain ⟨e,hq,n,p,q⟩ := total u b
  have k := a.2.1.balances.2.1
  change _ + z.due = r.period.account.now.total at n
  exact ⟨e,by omega,Nat.le_trans q c,p,by omega⟩

end Dogma.Cession.MovedAccrual.Funds
