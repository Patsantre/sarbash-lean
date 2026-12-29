import Dogma.OffsetTimeline
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Dogma.Plural.Against.Timeline
open Passive

theorem splitMoney (b : Debt) (f : Step → Bool) (es : List Step) :
    received b (es.filter f)+received b (es.filter (fun x => !f x))=received b es := by
  induction es with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp only [List.filter,h,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_false,if_true,received] <;> omega

theorem bounded (q) :
    (applied q).used≤(prior q).due ∧ (applied q).used≤q.a.price.b.units ∧
    (applied q).book.due+(applied q).used=(prior q).due ∧
    sum (applied q).book.credits=sum (prior q).credits+(applied q).used ∧
    (applied q).book.excess=(prior q).excess := by
  have k : (counter q).price.b.units≤q.a.price.b.units := Nat.sub_le ..
  simp only [applied,capacity]
  split <;> simp [credit] <;> split <;> simp [credit,sum] <;> omega

theorem balanced {q z} (h : run q=some z) :
    z.debt.due+sum z.debt.credits=q.a.loan.file.face ∧
    sum z.debt.credits+z.debt.excess=z.paidOnLoan+z.extinguished ∧
    z.works.openAmount+z.works.credited+z.extinguished=q.a.price.b.units ∧
    z.works.credited+z.works.extra=z.paidOnWork ∧
    z.paidOnLoan=received q.a.loan (shown q) ∧ z.paidOnWork=feePaid q.a q.t q.es := by
  obtain ⟨_,rfl⟩ := (gives ..).mp h
  obtain ⟨_,k,d,y,x⟩ := bounded q
  have m := splitMoney q.a.loan (earlier q.a) (shown q)
  change received q.a.loan (pre q)+received q.a.loan (later q)=_ at m
  have i := Passive.conserved q.a.loan (pre q) (start q.a.loan)
  have j := Passive.conserved q.a.loan (later q) (applied q).book
  change (prior q).due=q.a.loan.file.face-received q.a.loan (pre q) ∧
    (prior q).due+sum (prior q).credits=q.a.loan.file.face+0 ∧
    sum (prior q).credits+(prior q).excess=0+0+received q.a.loan (pre q) at i
  have w := (settle_iff (q.a.price.b.units-(applied q).used) (feePaid q.a q.t q.es) _).mp rfl
  simp only [answer,Balances,and_true] at w ⊢
  dsimp only at j
  refine ⟨j.2.1.trans ?_,j.2.2.trans ?_,?_,w.2.1⟩
  · rw [y,Nat.add_comm (sum (prior q).credits),←Nat.add_assoc,d,i.2.1,Nat.add_zero]
  · rw [y,x,←m]
    have eq := i.2.2
    simp only [Nat.zero_add] at eq
    rw [Nat.add_right_comm (sum (prior q).credits),eq,Nat.add_right_comm]
  · rw [Nat.add_comm _ (settle _ _).credited,w.1,Nat.sub_add_cancel k]

theorem extinguishedSeparately {q z} (h : run q=some z) :
    z.debt.due=q.a.loan.file.face-(z.paidOnLoan+z.extinguished) ∧
    z.works.openAmount=q.a.price.b.units-(z.paidOnWork+z.extinguished) := by
  obtain ⟨_,rfl⟩ := (gives ..).mp h
  obtain ⟨_,_,d,_⟩ := bounded q
  have i := (never_more q.a.loan (pre q)).2
  change (prior q).due=_ at i
  have j := (Passive.conserved q.a.loan (later q) (applied q).book).1
  have g := splitMoney q.a.loan (earlier q.a) (shown q)
  change received q.a.loan (pre q)+received q.a.loan (later q)=_ at g
  simp only [answer,settle]
  omega

theorem oneSource {q z} (h : run q=some z) :
    q.a.price.b=q.work.debt ∧ q.a.price.b.deal≠q.a.loan.file.deal ∧
    q.a.price.b.creditor=q.a.via ∧ q.a.price.b.debtor=q.a.loan.file.group.holders.one ∧
    q.a.loan.file.object=q.a.price.b.object ∧
    Qualifies q.work.job q.work.delivered ∧ q.work.delivered.what.units=q.work.job.units := by
  have w := (Project.origin ..).mp ((gate ..).mp ((gives ..).mp h).1).1
  obtain ⟨_,_,o,_,d,_,_,_,_,j,k,_,_,a,b,_,c,_⟩ := w
  rw [c]
  exact ⟨rfl,d,j,k,o,a,b⟩
end Dogma.Plural.Against.Timeline
