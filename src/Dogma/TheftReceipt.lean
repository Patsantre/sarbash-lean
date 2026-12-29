import Dogma.TheftOrder


set_option autoImplicit false
namespace Dogma.Impediment.Delay.Theft
open Redress.Delay
structure Case where
  sale : Origin
  calendar : Calendar
  failure : File
  theft : Loss
  holder : Custody
  atCut : Moment
  price : Edge.Record
  theftCaused : Bool
  deriving DecidableEq, Repr
def start (x : Case) := earlier x.calendar x.theft
def exposed (x : Case) (u : Onset) :=
  shiftsHere u x.calendar x.theft x.failure x.atCut

def sufficient (x : Case) :=
  let c := x.calendar
  let f := x.failure
  let m := x.price
  let e := x.theft
  let l := m.damage
  x.sale.b==c.debt && c.debt==f.breach.debt && f.breach.kind==Redress.Breach.missing &&
    f.breach.event==c.due && x.sale.formed.through c.due &&
    c.debt.debtor != c.debt.creditor && c.debt.units==1 && !blocked x.sale.initial &&
    later x.sale e x.atCut && openAt c 0 e.when && matched e x.atCut x.holder &&
    !interrupted c e && (!start x || known (statusAt f x.atCut)) &&
    m.breach==f.breach && m.portion==Part.mk 0 1 && e.when.through l.atTime &&
    l.atTime.through m.shown && m.shown.through x.atCut

def addressed (x : Case) :=
  let l := x.price.damage
  let c := x.calendar.debt
  l.deal==c.deal && l.obligation==c.key && l.id != c.key && l.victim==c.creditor &&
    l.responsibleFor==c.debtor && decide (0<l.units)
def complete (x : Case) := sufficient x && addressed x

def lateClaim (x : Case) :=
  if start x then Edge.calculate x.calendar ⟨0,1⟩ x.failure x.atCut x.price else none
def accidentClaim (x : Case) (u : Onset) :=
  Redress.consequence (Redress.Delay.incident (casualty x.theft 0 true)) x.atCut
    {x.price.damage with linked:=x.theftCaused} (exposed x u)

structure Result where
  fate : Fate
  delay : Option Redress.Fault.Result
  storage : Redress.Fault.Result
  risk : Bool
  forDelay : Option Bond
  forTheft : Option Bond
  total : Nat
  deriving DecidableEq, Repr

def hear (r : Reading) (u : Onset) (x : Case) : Option Result :=
  if complete x then
    let took := exposed x u
    let a := lateClaim x
    let b := accidentClaim x u
    let d := if start x then some (Redress.Fault.resolve .business .text x.failure x.atCut) else none
    some ⟨settleLoss r ⟨took,false,false⟩,d,localFault x.holder x.atCut,took,a,b,
      overlapCost a.isSome b.isSome x.price.damage.units⟩
  else none

theorem intake (x) : complete x=true ↔
    x.sale.b=x.calendar.debt ∧ x.calendar.debt=x.failure.breach.debt ∧
    x.failure.breach.kind=.missing ∧ x.failure.breach.event=x.calendar.due ∧
    x.sale.formed.through x.calendar.due=true ∧ x.calendar.debt.debtor≠x.calendar.debt.creditor ∧
    x.calendar.debt.units=1 ∧ blocked x.sale.initial=false ∧ Later x.sale x.theft x.atCut ∧
    openAt x.calendar 0 x.theft.when=true ∧ matched x.theft x.atCut x.holder=true ∧
    interrupted x.calendar x.theft=false ∧ (start x=false ∨ known (statusAt x.failure x.atCut)=true) ∧
    x.price.breach=x.failure.breach ∧ x.price.portion=⟨0,1⟩ ∧
    x.theft.when.through x.price.damage.atTime=true ∧
    x.price.damage.atTime.through x.price.shown=true ∧ x.price.shown.through x.atCut=true ∧
    addressed x=true := by
  simp [complete,sufficient,afterwards,and_assoc]

theorem invoice (r u x z) :
    hear r u x=some z ↔ complete x=true ∧
    z.fate=settleLoss r ⟨exposed x u,false,false⟩ ∧
    z.delay=(if start x then some (Redress.Fault.resolve .business .text x.failure x.atCut) else none) ∧
    z.storage=.diligent ∧ z.risk=exposed x u ∧
    z.forDelay=lateClaim x ∧ z.forTheft=accidentClaim x u ∧
    z.total=overlapCost z.forDelay.isSome z.forTheft.isSome x.price.damage.units := by
  cases h : complete x with
  | false => simp [hear,h]
  | true =>
    have k := (intake ..).mp h
    obtain ⟨_,_,_,_,_,_,_,_,_,_,m,_⟩ := k
    simp only [hear,h,if_true,Option.some.injEq,storage _ _ _ m]
    constructor
    · rintro rfl;exact ⟨trivial,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    · cases z
      simp only
      rintro ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      rfl
end Dogma.Impediment.Delay.Theft
