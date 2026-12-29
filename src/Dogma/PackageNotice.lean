import Dogma.PackageCourtProof
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 4800
namespace Dogma.Exchange.Batch.Package
open ExchangeTime.Ratio




structure Notice where
  delivery : Item Exit
  amount : Scale
  deriving Repr, DecidableEq

def reservedNow (c : Contract) (xs : Entries) (t : Moment) (h : Notice) :=
  let e := h.delivery
  let a := h.amount
  if !e.time.through t then some (Scale.mk 0 1) else
  if distinctNotice xs t ⟨e,0⟩ && directed c.cash e t &&
      choice c xs e.time .author .suspend a==some true then do
    let z ← read c xs t
    let .fixed y := available c z t .author .suspend | none
    some ⟨min (a.numerator*y.denominator) (y.numerator*a.denominator),a.denominator*y.denominator⟩
  else none

def Held (c : Contract) (xs : Entries) (t : Moment) (h : Notice) (k : Scale) :=
  let e := h.delivery
  let a := h.amount
  distinctNotice xs t ⟨e,0⟩=true ∧
  e.deal=c.cash.deal ∧ e.what.debt=c.cash.key ∧ e.what.who=c.cash.debtor ∧
  e.what.toWhom=c.cash.creditor ∧ e.time.through t=true ∧
  choice c xs e.time .author .suspend a=some true ∧
  ∃ z y, Journal c xs t z ∧ available c z t .author .suspend=.fixed y ∧
    k.numerator=min (a.numerator*y.denominator) (y.numerator*a.denominator) ∧
    k.denominator=a.denominator*y.denominator

theorem held_iff (c xs t h k) (now : h.delivery.time.through t=true) :
    reservedNow c xs t h=some k ↔ Held c xs t h k := by
  simp only [reservedNow,now,Bool.not_true,if_false,Bool.and_eq_true,beq_iff_eq,directed_iff,
    Held,←read_iff]
  have K : ∀ x y, Scale.mk x y=k ↔ k.numerator=x ∧ k.denominator=y := by
    intro x y
    cases k
    simp only [Scale.mk.injEq]
    exact ⟨fun ⟨g,r⟩ => ⟨g.symm,r.symm⟩,fun ⟨g,r⟩ => ⟨g.symm,r.symm⟩⟩
  cases read c xs t with
  | none => simp [Option.bind,bind]
  | some z =>
    cases w : available c z t .author .suspend <;>
      simp [Option.bind,bind,now,and_assoc,K] <;>
      split <;> simp_all [K,and_assoc]

theorem limit (c xs t z h k) (a : Journal c xs t z)
    (activeNow : active (details c) z t) (ordinary : c.rules={})
    (actual : Held c xs t h k) :
    0<k.denominator ∧ k.numerator*scale c ≤ (sums c z).missingPrice.numerator*k.denominator := by
  obtain ⟨_,_,_,_,_,_,e,w,y,b,d,n,q⟩ := actual
  have hz := Option.some.inj (((read_iff ..).mpr a).symm.trans ((read_iff ..).mpr b))
  subst w
  rw [author _ _ _ _ _ a activeNow ordinary,Range.fixed.injEq] at d
  subst y
  have l : 0<h.amount.denominator := by
    obtain ⟨s,_,w⟩ := Option.bind_eq_some.mp e
    change (available c s h.delivery.time .author .suspend).test h.amount=some true at w
    cases g : available c s h.delivery.time .author .suspend <;>
      simp [g,Range.test,permits] at w
    exact w.2.1
  rw [n,q,(divide a).2.2.1]
  refine ⟨Nat.mul_pos l (denominators a).1,?_⟩
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.min_le_right _ _)

def againstHold (c : Contract) (xs : Entries) (t : Moment) (n : Nat) (h : Notice) := do
  let k ← reservedNow c xs t h
  let z ← read c xs t
  let a ← court .accepted c {} xs t {} (priceClaim (details c) n)
  if a=Answer.pass ∧ (price c-z.paid-n)*k.denominator<k.numerator then some Answer.suspension
  else some a

end Dogma.Exchange.Batch.Package
