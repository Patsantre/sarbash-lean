import Dogma.RefusedClear
import Dogma.LateCalendar
set_option autoImplicit false
namespace Dogma.Deposit.Price.Obstacle
open Redress.Delay


def schedule (a : Offer) (finish : Moment) : Calendar :=
  let b := a.atPlace.claim
  ⟨b,a.due,[],if excused a then
    [⟨b,⟨0,b.units⟩,a.payment.time,finish,true,false⟩] else []⟩

theorem atRisk (a finish t i)
    (inside : i<a.atPlace.claim.units) (past : a.due.earlier t=true) :
    lateDebt (schedule a finish) i t=false ↔ excused a=true ∧ t.earlier finish=true := by
  have pos : 0<a.atPlace.claim.units := by omega
  cases e : excused a with
  | false => simp [lateDebt,late,openAt,paused,schedule,e,inside,past]
  | true =>
    have begin := ((shield a).mp e).2.2.2.2.1
    have whenDue : a.payment.time.through a.due=true := (Bool.and_eq_true ..).mp begin |>.2
    have starts : a.payment.time.earlier t=true := by
      simp only [Moment.before_iff,Moment.through_iff] at past whenDue ⊢
      omega
    have has : a.payment.time.through t=true := by simp [Moment.through,starts]
    cases now : t.earlier finish with
    | false =>
      simp [lateDebt,late,openAt,paused,schedule,e,inside,past,ongoing,now]
    | true =>
      simp [lateDebt,late,openAt,paused,schedule,e,inside,past,ongoing,now,has,
        affects,excuse,Part.fits,Part.covers,pos,Moment.trans starts now]

theorem stillDue (a finish t i gift) (inside : i<a.atPlace.claim.units)
    (past : a.due.earlier t=true) (safe : lateDebt (schedule a finish) i t=false) :
    openAt (schedule a finish) i t=true ∧ creditor (schedule a finish) i t=true ∧
    pricePaid a=false ∧ titleByDirectPayment a gift=false := by
  obtain ⟨h,_⟩ := (atRisk _ _ _ _ inside past).mp safe
  have alive : openAt (schedule a finish) i t=true := by simp [openAt,schedule,inside]
  have excluded : prevents (schedule a finish) i t=true := by
    apply (prevention_iff _ _ _ alive past ?_).mp safe
    simp [schedule,h]
  exact ⟨alive,(excludes _ _ _ excluded).2 alive,no_title _ _ h⟩

inductive Reading where | direct | sameEffect
  deriving Repr, DecidableEq



def condition (v : Reading) (r : Route) (p : Option Contribution) (xs : Tape)
    (t : Moment) (given : Bool) : Option Bool := do
  let s ← hear r p xs t
  match s with
  | .outstanding => some false
  | .paid => some given
  | .lodged (.out .buyer) => none
  | .lodged _ =>
    let d ← seen p t
    some (given && v==.sameEffect && d.receipt.time.through r.original.due)

theorem privateOnly (v r p xs t gift) (h : hear r p xs t=some .outstanding) :
    condition v r p xs t gift=some false := by simp [condition,h,bind,Option.bind]

theorem custody (v r p xs t gift s d)
    (h : hear r p xs t=some (.lodged s)) (received : seen p t=some d)
    (kept : s ≠ .out .buyer) :
    condition v r p xs t gift=some true ↔
      gift=true ∧ v=.sameEffect ∧ d.receipt.time.through r.original.due=true := by
  cases s <;> simp [condition,h,bind,Option.bind,received,and_assoc] at *
end Dogma.Deposit.Price.Obstacle
