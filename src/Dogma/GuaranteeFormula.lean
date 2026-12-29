import Dogma.GuaranteePrior
import Dogma.GuaranteeArithmetic
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
namespace Dogma.Guarantee.Revision.Calendar




def flexible (g : Undertaking) (l : Limit) (cut known : Moment) (base : Nat)
    (v : Reach) (via : Delivery) (x : Option Approval) : Pair :=
  let cap:=l.primary+l.extra
  let accepted:=x.bind fun z =>
    if counts g l.proposal l.start cut known z then some (min l.extra z.extra) else none
  ⟨cap,match accepted with
    | some k => some (min cap (base+k))
    | none => if shield v via then some (min cap base) else none⟩

theorem safe (g l cut known base v via x n)
    (h : (flexible g l cut known base v via x).inside=some n) :
    n ≤ l.primary+l.extra ∧ n ≤ base+l.extra ∧
    (base<n → ∃ z, x=some z ∧ counts g l.proposal l.start cut known z=true ∧ n≤base+z.extra) := by
  cases x with
  | none =>
    cases j : shield v via <;> simp [flexible,j] at h <;> omega
  | some z =>
    cases w : counts g l.proposal l.start cut known z with
    | false => cases j : shield v via <;> simp [flexible,j,w] at h <;> omega
    | true =>
      simp [flexible,w] at h
      exact ⟨by omega,by omega,fun _ => ⟨z,rfl,w,by omega⟩⟩

theorem shielded (g l cut known base v via)
    (protect : shield v via=true) :
    flexible g l cut known base v via none =
      ⟨l.primary+l.extra,some (min (l.primary+l.extra) base)⟩ := by
  simp [flexible,protect]

theorem agrees (g l cut known v via x) (effective : l.start.through cut=true) :
    flexible g l cut known l.primary v via x=increases g l cut known v via x := by
  cases x with
  | none =>
    simp [flexible,increases,effective,Nat.min_eq_right (Nat.le_add_right _ _)]
  | some z =>
    have k : l.primary+min l.extra z.extra≤l.primary+l.extra := by omega
    cases h : counts g l.proposal l.start cut known z <;>
      simp [flexible,increases,effective,h,Nat.min_eq_right k,Nat.min_eq_right (Nat.le_add_right _ _)]

def formulaAt (g : Undertaking) (f : Feed) (p : Proposal) (a : Authority)
    (es : List Key) (c : Consent) (v : Clock) (cut known : Moment)
    (u : Reach) (via : Delivery) (x : Option Approval) :=
  if priorCut g cut known then do
    let n ← Settlement.resolve f cut.day g.quantity
    if reached p a c v cut then
      let l ← growth g f p a es c v
      return flexible g l cut known n u via x
    else return ⟨n,some n⟩
  else none

theorem formula_iff (g f p a es c v cut known u via x z) :
    formulaAt g f p a es c v cut known u via x=some z ↔
    priorCut g cut known=true ∧ ∃ n, Settlement.Calculates f cut.day g.quantity n ∧
      ((reached p a c v cut=false ∧ z=⟨n,some n⟩) ∨
      (reached p a c v cut=true ∧ ∃ l, growth g f p a es c v=some l ∧
        z=flexible g l cut known n u via x)) := by
  cases h : priorCut g cut known <;> cases r : reached p a c v cut <;>
    simp [formulaAt,h,r,←Settlement.calculates,bind,Option.bind_eq_some,pure] <;> simp [eq_comm]

theorem protection (g f p a es c v cut known u via n cap)
    (on : reached p a c v cut=true) (cover : shield u via=true)
    (result : formulaAt g f p a es c v cut known u via none=some ⟨cap,some n⟩) :
    ∃ b, Settlement.Calculates f cut.day g.quantity b ∧ n=min cap b := by
  obtain ⟨_,b,w,k⟩ := (formula_iff ..).mp result
  rcases k with ⟨z,_⟩|⟨_,l,_,ok⟩
  · simp [on] at z
  rw [shielded _ _ _ _ _ _ _ cover] at ok
  cases ok
  exact ⟨b,w,rfl⟩

theorem fixedPast (g f h p a es c v cut known u via x) (agree : SameThrough cut f h) :
    formulaAt g f p a es c v cut known u via x =
    formulaAt g h p a es c v cut known u via x := by
  cases r : reached p a c v cut with
  | false =>
    simp only [formulaAt,r,if_false,constantThrough agree cut.day (Nat.le_refl _) g.quantity]
  | true =>
    have hp := ((Bool.and_eq_true ..).mp r).1
    change p.delivered.through cut=true at hp
    rw [Moment.through_iff] at hp
    have hd : p.delivered.day ≤ cut.day := by omega
    simp only [formulaAt,r,if_true,growth,assessed,constantThrough agree p.delivered.day hd g.quantity,
      constantThrough agree cut.day (Nat.le_refl _) g.quantity]

end Dogma.Guarantee.Revision.Calendar
