import Dogma.InternalJournal
import Dogma.TakeoverStart



set_option autoImplicit false

namespace Dogma.Assumption.Takeover.PaidAsNew
open Obligations.DebtAssumption (Clause)
open Internal (amount face born paid joined)

def retained (c : Clause) : Bool :=
  c == .ordinary || c == .solidary || c == .subsidiary



def check (x : Internal.Record) :=
  let a := x.text
  retained a.clause && a.ref.debt == 7 && a.ref.creditor == 1 &&
    a.ref.original == 2 && a.ref.incoming == 3 && a.delay.isNone &&
    a.subject.object == .money 1 && x.signed.all (fun s => born.through s.time) &&
    effective .originalParties a x.signed paid == some joined &&
    x.transfer == Compare.D.outlay (amount x) &&
    decide (0 < amount x) && decide (amount x ≤ face x)

structure Payment (x : Internal.Record) : Prop where
  kind : x.text.clause = .ordinary ∨ x.text.clause = .solidary ∨ x.text.clause = .subsidiary
  key : x.text.ref.debt = 7
  holder : x.text.ref.creditor = 1
  original : x.text.ref.original = 2
  incoming : x.text.ref.incoming = 3
  direct : x.text.delay = none
  money : x.text.subject.object = .money 1
  dates : ∀ s ∈ x.signed, born.through s.time = true
  formed : Made .originalParties x.text x.signed paid joined
  event : x.transfer = Compare.D.outlay (amount x)
  positive : 0 < amount x
  cap : amount x ≤ face x

theorem check_iff (x) : check x = true ↔ Payment x := by
  cases d : x.text.delay <;>
    simp only [check,retained,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
      List.all_eq_true,made,decide_eq_true_eq,or_assoc,and_assoc,d]
  · constructor
    · rintro ⟨k,i,c,o,n,_,u,t,m,e,p,b⟩
      exact ⟨k,i,c,o,n,d,u,t,m,e,p,b⟩
    · intro h
      exact ⟨h.kind,h.key,h.holder,h.original,h.incoming,rfl,h.money,h.dates,
        h.formed,h.event,h.positive,h.cap⟩
  · constructor
    · rintro ⟨_,_,_,_,_,no,_⟩
      cases no
    · intro h
      rw [h.direct] at d
      cases d

theorem secondary (x) (h : Payment x) (sub : x.text.clause = .subsidiary) :
    let c : Case := ⟨x.text,x.signed,.originalParties,.later⟩
    start c paid = some joined ∧ (switched c joined).additional = 2 ∧
      (switched c joined).debt.debtor = 3 ∧ (switched c joined).debt.creditor = 1 ∧
      Secondary.Established .citation (switched c joined) paid := by
  let c : Case := ⟨x.text,x.signed,.originalParties,.later⟩
  have e : start c paid = some joined :=
    (started ..).mpr ⟨sub,h.formed,.inr rfl⟩
  obtain ⟨a,b,d,_⟩ := follows c _ _ e
  exact ⟨e,a.trans h.original,b.trans h.incoming,d.trans h.holder,(after c _ _ e).2.2.2⟩



def allocate (x : Internal.Record) (t : Internal.Timing) (f : Internal.Facts)
    (v : Internal.Reading) : Option Internal.Decision :=
  if check x && Internal.supports x t f then
    some ((Internal.exception (Internal.agreement x t f.file) f.file.nature).getD
      (Internal.part x v f.own))
  else none

theorem previous (x : Internal.Record) (t f v) :
    Internal.result x t f v =
      if x.text.clause = .ordinary then allocate x t f v else none := by
  by_cases c : x.text.clause = .ordinary
  · have e : Internal.proper x = check x := by
      simp [check,retained,Internal.proper,Internal.parties,c]
    simp only [Internal.result,allocate,e,if_pos c]
  · simp [Internal.result,Internal.proper,Internal.parties,c]



def Clear (x : Internal.Record) (t : Internal.Timing) (f : Internal.Facts) :=
  f.file.complete = .yes ∧ (¬ ∃ p, Internal.Deal x t f.file p) ∧ f.file.nature = .no

def Share (x : Internal.Record) (f : Internal.Facts) (v : Internal.Reading) (y : Nat) :=
  (v = .part ∨ amount x = face x) ∧
    ∃ k, f.own = some k ∧ 0 < y ∧ k + y = amount x

theorem claim_iff (x t f v y) :
    allocate x t f v = some (.claim y) ↔
      Payment x ∧ Internal.Supports x t f ∧ Clear x t f ∧ Share x f v y := by
  have exc (a b : Evidence) (d : Internal.Decision) :
      (Internal.exception a b).getD d = .claim y ↔
      a = .no ∧ b = .no ∧ d = .claim y := by
    cases a <;> cases b <;> simp [Internal.exception]
  unfold allocate
  split
  · next h =>
    rw [Bool.and_eq_true,check_iff,Internal.linked] at h
    simp only [Option.some.injEq,exc,(Internal.agreed ..).2,Clear,h.1,h.2,true_and,and_assoc]
    suffices Internal.part x v f.own = .claim y ↔ Share x f v y by rw [this]
    have bound := h.1.cap
    unfold Internal.part Share
    generalize amount x = m at bound ⊢
    generalize face x = n at bound ⊢
    cases v <;> cases f.own <;> simp <;> (repeat' split) <;> simp <;> omega
  · next h =>
    rw [Bool.and_eq_true,check_iff,Internal.linked] at h
    exact iff_of_false (by simp) fun k => h ⟨k.1,k.2.1⟩



theorem basis_iff (x t f v y) :
    allocate x t f v = some (.claim y) ↔
    Payment x ∧ Internal.Supports x t f ∧ (v = .part ∨ amount x = face x) ∧
      0 < y ∧ Mixed.E.status (Internal.reasons x t f v) (Internal.path v y) = .supported := by
  rw [claim_iff,Internal.liability]
  constructor
  · rintro ⟨h,s,⟨c,a,b⟩,w,k,u,p,q⟩
    exact ⟨h,s,w,p,c,a,b,k,u,by omega⟩
  · rintro ⟨h,s,w,p,c,a,b,k,u,e⟩
    exact ⟨h,s,⟨c,a,b⟩,w,k,u,p,by omega⟩

end Dogma.Assumption.Takeover.PaidAsNew
