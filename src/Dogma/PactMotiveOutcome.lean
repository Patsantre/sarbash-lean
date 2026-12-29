import Dogma.PactMotive




set_option autoImplicit false
namespace Dogma.PactMotive
open Personal Personal.Promise Personal.Promise.Triangle
open Backing.Schedule (Plan order onTime answer)
open Receipts (History View)


def creditor (w : Writing) (p : Plan) (t : Moment) : Option (Bool × View) :=
  if check w p t then answer p (clause w) t else none

def Ready (w : Writing) (p : Plan) (t : Moment) : Prop :=
  Signed w p t ∧ order p t = true ∧ History (account p) p.currency t p.paid


def Outcome (w : Writing) (p : Plan) (t : Moment) (b : Bool) (z : View) : Prop :=
  onTime p = b ∧
  (∃ n, Received p.price t p.paid n ∧ Balances p.price.units n z.account) ∧
  (∀ r, z.request = some r ↔ OwesUnder w p t r)

theorem projection (w p t) (h : Signed w p t) :
    creditor w p t = Agreed.examine (withFee w 0) p t := by
  have k := (check_iff ..).mpr h
  have a := ((Bool.and_eq_true ..).mp k).2
  unfold creditor Agreed.examine
  rw [if_pos k, if_pos a]
  rfl

theorem ready_iff (w p t) :
    (∃ b z, creditor w p t = some (b,z)) ↔ Ready w p t := by
  by_cases h : Signed w p t
  · have a := ((Bool.and_eq_true ..).mp ((check_iff ..).mpr h)).2
    rw [projection w p t h, Agreed.complete]
    simp only [Ready, h, a, true_and]
  · simp [Ready, creditor, check_iff, h]

private theorem necessary (w p t b z) (h : creditor w p t = some (b,z)) :
    Ready w p t ∧ Outcome w p t b z := by
  have ok := (ready_iff ..).mp ⟨b,z,h⟩
  have old := (projection w p t ok.1).symm.trans h
  unfold creditor at h
  rw [if_pos ((check_iff ..).mpr ok.1)] at h
  obtain ⟨_,eval,timely⟩ := (Backing.Schedule.result ..).mp h
  obtain ⟨_,n,paid,bal,_⟩ := (Receipts.evaluate_iff ..).mp eval
  exact ⟨ok,timely,⟨n,paid,bal⟩,fun r => Agreed.exactAmount _ _ _ _ _ old r⟩

theorem outcome_unique (w p t b z b' z')
    (h : Outcome w p t b z) (g : Outcome w p t b' z') : (b,z) = (b',z') := by
  obtain ⟨hb,⟨n,hn,ha⟩,hr⟩ := h
  obtain ⟨hb',⟨m,hm,ha'⟩,hr'⟩ := g
  rw [← received_iff] at hn hm
  rw [← settle_iff, ← hn] at ha
  rw [← settle_iff, ← hm] at ha'
  have eqA := ha.symm.trans ha'
  have eqR : z.request = z'.request := by
    cases u : z.request with
    | some r => exact ((hr' r).mpr ((hr r).mp u)).symm
    | none =>
      cases v : z'.request with
      | none => rfl
      | some r =>
        have q := (hr r).mpr ((hr' r).mp v)
        rw [u] at q
        contradiction
  cases z
  cases z'
  simp only [Prod.mk.injEq, View.mk.injEq]
  exact ⟨hb.symm.trans hb',eqA,eqR⟩

theorem creditor_iff (w p t b z) :
    creditor w p t = some (b,z) ↔ Ready w p t ∧ Outcome w p t b z := by
  refine ⟨necessary w p t b z, ?_⟩
  rintro ⟨ok,res⟩
  obtain ⟨b',z',h⟩ := (ready_iff ..).mpr ok
  rw [outcome_unique _ _ _ _ _ _ _ res (necessary _ _ _ _ _ h).2]
  exact h

theorem claim_iff (w p t r) :
    (∃ b z, creditor w p t = some (b,z) ∧ z.request = some r) ↔
    Ready w p t ∧ OwesUnder w p t r := by
  constructor
  · rintro ⟨b,z,h,d⟩
    obtain ⟨ok,_,_,hr⟩ := (creditor_iff ..).mp h
    exact ⟨ok,(hr r).mp d⟩
  · rintro ⟨ok,hr⟩
    obtain ⟨b,z,h⟩ := (ready_iff ..).mpr ok
    exact ⟨b,z,h,((necessary _ _ _ _ _ h).2.2.2 r).mpr hr⟩

theorem noClaim_iff (w p t) :
    (∃ b z, creditor w p t = some (b,z) ∧ z.request = none) ↔
    Ready w p t ∧ p.price.units ≤ volume p.price t p.paid := by
  constructor
  · rintro ⟨b,z,h,d⟩
    obtain ⟨ok,_,_,hr⟩ := (creditor_iff ..).mp h
    refine ⟨ok,Nat.le_of_not_lt fun low => ?_⟩
    have due : ∃ r, z.request = some r := ⟨_, (hr _).mpr ⟨low,rfl⟩⟩
    simp [d] at due
  · rintro ⟨ok,all⟩
    obtain ⟨b,z,h⟩ := (ready_iff ..).mpr ok
    refine ⟨b,z,h,?_⟩
    cases d : z.request with
    | none => rfl
    | some r =>
      have due := ((claim_iff w p t r).mp ⟨b,z,h,d⟩).2
      exact False.elim (Nat.not_lt_of_le all due.1)


theorem agreed_iff (w p t b z) :
    Agreed.examine w p t = some (b,z) ↔
      confirm w p t = some .ordinary ∧ creditor w p t = some (b,z) := by
  rw [← oldCheck_iff]
  by_cases h : Agreed.accepts w p t = true
  · have s := (confirm_iff ..).mp ((oldCheck_iff ..).mp h)
    simp [Agreed.examine,creditor,h,(check_iff ..).mpr s.1]
  · simp [Agreed.examine,h]

theorem review_iff (w p t b z) :
    review w p t = some (b,z) ↔ (date w).through p.contract.concluded = true ∧
      confirm w p t = some .ordinary ∧ creditor w p t = some (b,z) := by
  rw [Agreed.early,agreed_iff]

theorem differentGate (w p t b z) (h : creditor w p t = some (b,z)) :
    Agreed.examine w p t = none ↔ 0 < (basis w).consideration := by
  have s := ((creditor_iff ..).mp h).1.1
  cases e : (basis w).consideration with
  | zero =>
    have c : confirm w p t = some .ordinary :=
      (confirm_iff ..).mpr ⟨s,e,by rw [← s.1,e]⟩
    rw [(agreed_iff ..).mpr ⟨c,h⟩]
    simp
  | succ n =>
    have a : ¬ Agreed.accepts w p t = true := by
      intro a
      have q := ((confirm_iff ..).mp ((oldCheck_iff ..).mp a)).2.1
      rw [e] at q
      contradiction
    simp [Agreed.examine,a]

theorem motives (w : Writing) (p t) (m : Motive) (x : Option Fee) :
    creditor {w with motive := m, side := x} p t = creditor w p t := rfl



theorem sameCreditor (w p t n) (h : basis w = w.giver.terms) :
    creditor (withFee w n) p t = creditor w p t := by
  have a : check (withFee w n) p t = check w p t :=
    Bool.eq_iff_iff.mpr (by rw [check_iff, check_iff, sameSignatures w p t n h])
  unfold creditor
  rw [a]
  rfl

end Dogma.PactMotive
