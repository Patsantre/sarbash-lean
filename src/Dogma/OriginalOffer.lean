import Dogma.OriginalTrack




set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack
open Receipt Later Redress Redress.Cooperate

def retained (a : Ledger) (x : Book) (o : Offer) :=
  o.papers.original.all fun (d : DebtPaper) =>
    linked a d && x.reports.all (fun r => r.delivered != some d.number)

def Unspent (a : Ledger) (x : Book) (o : Offer) :=
  ∀ d, o.papers.original = some d → Stable a d ∧ ∀ r ∈ x.reports, r.delivered ≠ some d.number

theorem retained_iff (a x o) : retained a x o = true ↔ Unspent a x o := by
  unfold retained Unspent
  cases o.papers.original <;> simp [Option.all,linked_iff,List.all_eq_true]

theorem no_second {a x o d r} (u : Unspent a x o) (q : o.papers.original = some d)
    (m : r ∈ x.reports) : r.delivered ≠ some d.number := (u d q).2 r m

def inspect (i : Input) : Option Book := do
  let x ← check i.ledger
  if i.offer.all (retained i.ledger x) then some x else none

def CourseAt (i : Input) (x : Book) :=
  Tracked i.ledger x ∧ ∀ o, i.offer = some o → Unspent i.ledger x o

theorem inspect_iff (i x) : inspect i = some x ↔ CourseAt i x := by
  simp only [inspect,CourseAt,bind,Option.bind_eq_some,Defects.if_result,Option.some.injEq,
    check_iff]
  cases i.offer <;> simp [Option.all,retained_iff]

def current (a : Ledger) (x : Book) (o : Offer) :=
  o.protest.any fun p => identifies a.file x.base o.act.time o.papers p &&
    refused (Portion.checked (tender a x o) (request a o p)) a.file.mode

def DenialAt (a : Ledger) (x : Book) (o : Offer) :=
  ∃ p, o.protest = some p ∧ Identifies a.file x.base o.act.time o.papers p ∧
    Denied (Portion.checked (tender a x o) (request a o p)) a.file.mode

theorem current_iff (a x o) : current a x o = true ↔ DenialAt a x o := by
  cases m : o.protest <;> simp [current,DenialAt,m,Option.any,identifies_iff,refused_iff]

def active (i : Input) (x : Book) :=
  i.offer.any fun o => standing i.ledger x o && current i.ledger x o

def allowed (v : When) (w : Scope) (i : Input) (x : Book) : Option Delay.Part := do
  let o ← i.offer
  if standing i.ledger x o && o.ready &&
    (current i.ledger x o || (w == .carry && carry v i x o))
  then some (Portion.rangeOf (tender i.ledger x o)) else none

def Covered (v : When) (w : Scope) (i : Input) (x : Book) (z : Delay.Part) :=
  ∃ o, i.offer = some o ∧ Standing i.ledger x o ∧ o.ready = true ∧
    (DenialAt i.ledger x o ∨ w = .carry ∧ Carried v i x o) ∧
    z = ⟨total i.ledger.entries,total i.ledger.entries + o.act.what.units⟩

theorem allowed_iff (v w i x z) : allowed v w i x = some z ↔ Covered v w i x z := by
  simp only [allowed,Covered,bind,Option.bind_eq_some,Defects.if_result,Option.some.injEq,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,standing_iff,current_iff,carry_iff,and_assoc]
  constructor
  · rintro ⟨o,h,g,r,m,k⟩; exact ⟨o,h,g,r,m,k.symm.trans (range_eq g)⟩
  · rintro ⟨o,h,g,r,m,k⟩; exact ⟨o,h,g,r,m,(range_eq g).trans k.symm⟩

def late (v : When) (w : Scope) (c : Cause) (i : Input) (x : Book) :=
  (allowed v w i x).isSome || (c == .special && active i x)

def decideOn (v : When) (w : Scope) (c : Cause) (i : Input) (x : Book) : Result :=
  ⟨status v i.ledger x,priorOpen v i x,active i x,late v w c i x,allowed v w i x⟩

def examine (v : When) (w : Scope) (c : Cause) (i : Input) :=
  (inspect i).map (decideOn v w c i)

def Describes (v : When) (w : Scope) (c : Cause) (i : Input) (r : Result) :=
  ∃ x, CourseAt i x ∧
    r.account.original = x.base ∧ total i.ledger.entries + r.account.left = x.base.units ∧
    (r.account.confirm = true ↔ ∃ e t, (e,t) ∈ i.ledger.entries.zip x.reports ∧
      Series.anyOpen (pending v i.ledger x.base e t) = true) ∧
    (r.previous = true ↔ ∃ p, i.prior = some p ∧ Continuing v i.ledger x p) ∧
    (r.fresh = true ↔ ∃ o, i.offer = some o ∧ Standing i.ledger x o ∧ DenialAt i.ledger x o) ∧
    (r.creditorLate = true ↔ (∃ z, Covered v w i x z) ∨ c = .special ∧ r.fresh = true) ∧
    ∀ z, r.protectedPart = some z ↔ Covered v w i x z

theorem active_iff (i x) : active i x = true ↔
    ∃ o, i.offer = some o ∧ Standing i.ledger x o ∧ DenialAt i.ledger x o := by
  cases m : i.offer <;> simp [active,m,Option.any,standing_iff,current_iff]

theorem late_iff (v w c i x) : late v w c i x = true ↔
    (∃ z, Covered v w i x z) ∨ c = .special ∧ active i x = true := by
  simp only [late,←allowed_iff,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  cases allowed v w i x <;> simp

private theorem account_eq (a b : Active.Status) (k : b.original = a.original)
    (l : a.left = b.left) (m : a.confirm = b.confirm) : a = b := by
  cases a; cases b
  simp_all only [Active.Status.mk.injEq,and_self]

theorem examine_iff (v w c i r) : examine v w c i = some r ↔ Describes v w c i r := by
  constructor
  · unfold examine
    cases h : inspect i with
    | none => simp
    | some x =>
      rintro ⟨⟩
      have u := (inspect_iff ..).mp h
      exact ⟨x,u,rfl,(money u.1 v).2,outstanding_iff ..,previous_iff ..,
        active_iff ..,late_iff ..,allowed_iff v w i x⟩
  · rintro ⟨x,h,b,s,q,p,n,d,t⟩
    have eqP := Bool.eq_iff_iff.mpr ((previous_iff ..).trans p.symm)
    have eqN := Bool.eq_iff_iff.mpr ((active_iff ..).trans n.symm)
    rw [←eqN] at d
    have eqD := Bool.eq_iff_iff.mpr ((late_iff ..).trans d.symm)
    have eqQ := Bool.eq_iff_iff.mpr ((outstanding_iff ..).trans q.symm)
    have eqL : (status v i.ledger x).left = r.account.left :=
      Nat.add_left_cancel ((money h.1 v).2.trans s.symm)
    have eqA : status v i.ledger x = r.account := account_eq _ _ b eqL eqQ
    have eqT : allowed v w i x = r.protectedPart := by
      simp only [←allowed_iff] at t
      cases u : allowed v w i x with
      | some z => exact ((t z).mpr u).symm
      | none =>
        cases j : r.protectedPart with
        | none => rfl
        | some z => have := (t z).mp j; rw [u] at this; contradiction
    rw [examine,(inspect_iff ..).mpr h]
    cases r
    simp only [Option.map,decideOn,eqA,eqP,eqN,eqD,eqT]

theorem units_iff (v w c i n) :
    ((examine v w c i).bind Result.protectedPart).any (fun z => z.covers n) = true ↔
    ∃ x o, CourseAt i x ∧ i.offer = some o ∧ Standing i.ledger x o ∧ o.ready = true ∧
      (DenialAt i.ledger x o ∨ w = .carry ∧ Carried v i x o) ∧
      total i.ledger.entries ≤ n ∧ n < total i.ledger.entries + o.act.what.units := by
  have mem (z : Option Delay.Part) :
      z.any (fun p => p.covers n) = true ↔ ∃ p, z = some p ∧ p.covers n = true := by
    cases z <;> simp [Option.any]
  have a (z) : (examine v w c i).bind Result.protectedPart = some z ↔
      ∃ x, CourseAt i x ∧ Covered v w i x z := by
    simp only [examine,←inspect_iff,←allowed_iff]
    cases inspect i <;> simp [decideOn,Option.map,Option.bind]
  rw [mem]
  simp only [a,Covered,Delay.Part.covers,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨x,h,o,t,g,r,d,rfl⟩,lo,hi⟩; exact ⟨x,o,h,t,g,r,d,lo,hi⟩
  · rintro ⟨x,o,h,t,g,r,d,lo,hi⟩; exact ⟨_,⟨x,h,o,t,g,r,d,rfl⟩,lo,hi⟩

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack
