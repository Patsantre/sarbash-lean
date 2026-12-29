import Dogma.ReceiptWindow
set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During
open Receipt Later Redress Redress.Cooperate

def current (clock : Window) (a : Ledger) (x : Book) (o : Offer) :=
  o.protest.any fun p => identifies a.file x.base o.act.time o.papers p &&
    refusal clock (Portion.checked (tender a x o) (request a o p)) a.file.mode

def DenialAt (clock : Window) (a : Ledger) (x : Book) (o : Offer) :=
  ∃ p, o.protest = some p ∧ Identifies a.file x.base o.act.time o.papers p ∧
    Refusal clock (Portion.checked (tender a x o) (request a o p)) a.file.mode

theorem current_iff (clock : Window) (a x o) : current clock a x o = true ↔ DenialAt clock a x o := by
  cases m : o.protest <;> simp [current,DenialAt,m,Option.any,identifies_iff,refusal_iff]

def active (clock : Window) (i : Input) (x : Book) :=
  i.offer.any fun o => standing i.ledger x o && current clock i.ledger x o

def allowed (clock : Window) (v : When) (w : Scope) (i : Input) (x : Book) : Option Delay.Part := do
  let o ← i.offer
  if standing i.ledger x o && o.ready &&
    (current clock i.ledger x o || (w == .carry && carry v i x o))
  then some (Portion.rangeOf (tender i.ledger x o)) else none

def Covered (clock : Window) (v : When) (w : Scope) (i : Input) (x : Book) (z : Delay.Part) :=
  ∃ o, i.offer = some o ∧ Standing i.ledger x o ∧ o.ready = true ∧
    (DenialAt clock i.ledger x o ∨ w = .carry ∧ Carried v i x o) ∧
    z = ⟨total i.ledger.entries,total i.ledger.entries + o.act.what.units⟩

theorem allowed_iff (clock : Window) (v w i x z) : allowed clock v w i x = some z ↔ Covered clock v w i x z := by
  simp only [allowed,Covered,bind,Option.bind_eq_some,Defects.if_result,Option.some.injEq,
    Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,standing_iff,current_iff,carry_iff,and_assoc]
  constructor
  · rintro ⟨o,h,g,r,m,k⟩; exact ⟨o,h,g,r,m,k.symm.trans (range_eq g)⟩
  · rintro ⟨o,h,g,r,m,k⟩; exact ⟨o,h,g,r,m,(range_eq g).trans k.symm⟩

def late (clock : Window) (v : When) (w : Scope) (c : Cause) (i : Input) (x : Book) :=
  (allowed clock v w i x).isSome || (c == .special && active clock i x)

def decideOn (clock : Window) (v : When) (w : Scope) (c : Cause) (i : Input) (x : Book) : Result :=
  ⟨status v i.ledger x,priorOpen v i x,active clock i x,late clock v w c i x,allowed clock v w i x⟩

def examine (clock : Window) (v : When) (w : Scope) (c : Cause) (i : Input) :=
  (inspect i).map (decideOn clock v w c i)

def Describes (clock : Window) (v : When) (w : Scope) (c : Cause) (i : Input) (r : Result) :=
  ∃ x, CourseAt i x ∧
    r.account.original = x.base ∧ total i.ledger.entries + r.account.left = x.base.units ∧
    (r.account.confirm = true ↔ ∃ e t, (e,t) ∈ i.ledger.entries.zip x.reports ∧
      Series.anyOpen (pending v i.ledger x.base e t) = true) ∧
    (r.previous = true ↔ ∃ p, i.prior = some p ∧ Continuing v i.ledger x p) ∧
    (r.fresh = true ↔ ∃ o, i.offer = some o ∧ Standing i.ledger x o ∧ DenialAt clock i.ledger x o) ∧
    (r.creditorLate = true ↔ (∃ z, Covered clock v w i x z) ∨ c = .special ∧ r.fresh = true) ∧
    ∀ z, r.protectedPart = some z ↔ Covered clock v w i x z

theorem active_iff (clock : Window) (i x) : active clock i x = true ↔
    ∃ o, i.offer = some o ∧ Standing i.ledger x o ∧ DenialAt clock i.ledger x o := by
  cases m : i.offer <;> simp [active,m,Option.any,standing_iff,current_iff]

theorem late_iff (clock : Window) (v w c i x) : late clock v w c i x = true ↔
    (∃ z, Covered clock v w i x z) ∨ c = .special ∧ active clock i x = true := by
  simp only [late,←allowed_iff,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  cases allowed clock v w i x <;> simp

private theorem account_eq (a b : Active.Status) (k : b.original = a.original)
    (l : a.left = b.left) (m : a.confirm = b.confirm) : a = b := by
  cases a; cases b
  simp_all only [Active.Status.mk.injEq,and_self]

theorem examine_iff (clock : Window) (v w c i r) : examine clock v w c i = some r ↔ Describes clock v w c i r := by
  constructor
  · unfold examine
    cases h : inspect i with
    | none => simp
    | some x =>
      rintro ⟨⟩
      have u := (inspect_iff ..).mp h
      exact ⟨x,u,rfl,(Ordered.money u.1 v).2,outstanding_iff ..,previous_iff ..,
        active_iff ..,late_iff ..,allowed_iff clock v w i x⟩
  · rintro ⟨x,h,b,s,q,p,n,d,t⟩
    have eqP := Bool.eq_iff_iff.mpr ((previous_iff ..).trans p.symm)
    have eqN := Bool.eq_iff_iff.mpr ((active_iff ..).trans n.symm)
    rw [←eqN] at d
    have eqD := Bool.eq_iff_iff.mpr ((late_iff ..).trans d.symm)
    have eqQ := Bool.eq_iff_iff.mpr ((outstanding_iff ..).trans q.symm)
    have eqL : (status v i.ledger x).left = r.account.left :=
      Nat.add_left_cancel ((Ordered.money h.1 v).2.trans s.symm)
    have eqA : status v i.ledger x = r.account := account_eq _ _ b eqL eqQ
    have eqT : allowed clock v w i x = r.protectedPart := by
      simp only [←allowed_iff] at t
      cases u : allowed clock v w i x with
      | some z => exact ((t z).mpr u).symm
      | none =>
        cases j : r.protectedPart with
        | none => rfl
        | some z => have := (t z).mp j; rw [u] at this; contradiction
    rw [examine,(inspect_iff ..).mpr h]
    cases r
    simp only [Option.map,decideOn,eqA,eqP,eqN,eqD,eqT]

theorem units_iff (clock : Window) (v w c i n) :
    ((examine clock v w c i).bind Result.protectedPart).any (fun z => z.covers n) = true ↔
    ∃ x o, CourseAt i x ∧ i.offer = some o ∧ Standing i.ledger x o ∧ o.ready = true ∧
      (DenialAt clock i.ledger x o ∨ w = .carry ∧ Carried v i x o) ∧
      total i.ledger.entries ≤ n ∧ n < total i.ledger.entries + o.act.what.units := by
  have mem (z : Option Delay.Part) :
      z.any (fun p => p.covers n) = true ↔ ∃ p, z = some p ∧ p.covers n = true := by
    cases z <;> simp [Option.any]
  have a (z) : (examine clock v w c i).bind Result.protectedPart = some z ↔
      ∃ x, CourseAt i x ∧ Covered clock v w i x z := by
    simp only [examine,←inspect_iff,←allowed_iff]
    cases inspect i <;> simp [decideOn,Option.map,Option.bind]
  rw [mem]
  simp only [a,Covered,Delay.Part.covers,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨x,h,o,t,g,r,d,rfl⟩,lo,hi⟩; exact ⟨x,o,h,t,g,r,d,lo,hi⟩
  · rintro ⟨x,o,h,t,g,r,d,lo,hi⟩; exact ⟨_,⟨x,h,o,t,g,r,d,rfl⟩,lo,hi⟩

end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During
