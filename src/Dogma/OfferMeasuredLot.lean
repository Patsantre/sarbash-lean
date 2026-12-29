import Dogma.OfferScaleDiary






set_option autoImplicit false
namespace Dogma.OfferScale.MeasuredLot
open Redress Redress.Cooperate

def tender (x : Input) (p : Instalments.Policy) : Portion.Tender :=
  {Trial.original x with policy:=p}

def full (x : Input) := x.offer.act.what.units == (rest x).units

def portion (x : Input) :=
  if full x then x else
    {x with debt:={x.debt with
      units:=volume x.debt x.offer.act.time x.paid + x.offer.act.what.units}}

def canInsist (x : Input) (p : Instalments.Policy) :=
  full x || Portion.clear (tender x p)

def inspect (x : Input) (p : Instalments.Policy) :=
  if canInsist x p then (run (portion x)).late else Evidence.no

def checked (x : Input) (p : Instalments.Policy) :=
  if x.reply.time.through x.cut && Trace.ordered (Diary.events x)
  then some (inspect x p,(rest x).units) else none

def Claim (x : Input) (p : Instalments.Policy) :=
  Diary.AtCut x ∧
  (x.offer.act.what.units = (rest x).units ∨ Portion.Related (tender x p)) ∧
  DelayByRefusal (portion x)

theorem selected (x p) : canInsist x p = true ↔
    x.offer.act.what.units = (rest x).units ∨ Portion.Related (tender x p) := by
  simp only [canInsist,full,Bool.or_eq_true,beq_iff_eq,Portion.clear_iff]

theorem inspection (x p) : inspect x p = .yes ↔
    (x.offer.act.what.units = (rest x).units ∨ Portion.Related (tender x p)) ∧
      DelayByRefusal (portion x) := by
  simp only [inspect,←selected,←late_iff]
  split <;> simp_all

theorem result (x p e n) : checked x p = some (e,n) ↔
    Diary.AtCut x ∧ inspect x p = e ∧
    ∃ v, Received x.debt x.offer.act.time x.paid v ∧ x.debt.units - v = n := by
  rw [←balance_iff]
  simp only [checked,Diary.AtCut,←Trace.ordered_iff,←Bool.and_eq_true]
  split <;> simp_all <;> intro <;> rfl

theorem yes (x p) : (∃ n, checked x p = some (.yes,n)) ↔ Claim x p := by
  simp only [result,inspection,←balance_iff,Claim]
  simp [and_assoc]

theorem projected (x p) (h : x.offer.act.what.units = (rest x).units) :
    checked x p = Diary.ask x := by
  simp [checked,inspect,canInsist,portion,full,h,Diary.ask,Diary.checked]
  split <;> rfl

theorem bounds (x p) (h : Claim x p) :
    x.offer.received=false ∧ 0 < x.offer.act.what.units ∧
    x.offer.act.what.units ≤ (rest x).units ∧ Measured x := by
  have a := h.2.2
  have j := (rejected_amount ((late_iff _).mpr a))
  have u : (portion x).offer.received = false ∧ 0 < (portion x).offer.act.what.units ∧
      Measured (portion x) :=
    ⟨j.1,j.2.1 ▸ j.2.2,a.1.2.2.2⟩
  have v : x.offer.received=false ∧ 0 < x.offer.act.what.units ∧ Measured x := by
    unfold portion at u
    split at u <;> exact u
  refine ⟨v.1,v.2.1,?_,v.2.2⟩
  rcases h.2.1 with eq|part
  · exact Nat.le_of_eq eq
  · have b := Portion.bounds _ ((Portion.clear_iff ..).mpr part)
    simp only [Delay.Part.fits,Portion.rangeOf,Portion.paidFirst,tender,Trial.original,
      rest,DefaultTime.remaining,scene,Bool.and_eq_true,decide_eq_true_eq] at b ⊢
    omega
end Dogma.OfferScale.MeasuredLot
