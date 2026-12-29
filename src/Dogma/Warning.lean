import Dogma.MeansExamples
set_option autoImplicit false




namespace Dogma.Secondary.Warning

structure Process where
  obligation : Relation
  callId : Key
  called : Moment
  amount : Nat
  suit : Option (Key × Moment)
  deriving Repr, DecidableEq

structure Act where
  fromParty : Person
  toParty : Person
  forId : Key
  deriving DecidableEq, Repr

abbrev DeliveryRecord := Item Act

def good (p : Process) (event : DeliveryRecord) (key : Key) (start stop : Moment) :=
  p.obligation.debt.deal == event.deal && event.what.fromParty == p.obligation.additional &&
  event.what.toParty == p.obligation.debt.debtor && event.what.forId == key &&
  start.earlier event.time && event.time.earlier stop

def Proper (p : Process) (e : DeliveryRecord) (key : Key) (start stop : Moment) :=
  p.obligation.debt.deal = e.deal ∧ e.what.fromParty = p.obligation.additional ∧
  e.what.toParty = p.obligation.debt.debtor ∧ e.what.forId = key ∧
  start.earlier e.time = true ∧ e.time.earlier stop = true

theorem good_iff (p : Process) (e : DeliveryRecord) (key : Key) (s t : Moment) :
    good p e key s t = true ↔ Proper p e key s t := by
  simp [good,Proper,and_assoc]

def informed (p : Process) (pay : Moment) (letters : List DeliveryRecord) :=
  letters.any (fun e => good p e p.callId p.called pay)

def joined (p : Process) (pay : Moment) (records : List DeliveryRecord) :=
  p.suit.all fun law =>
    !law.2.earlier pay || records.any (fun e => good p e law.1 law.2 pay)

def duties (p : Process) (pay : Moment) (letters records : List DeliveryRecord) :=
  informed p pay letters && joined p pay records

theorem duties_iff (p : Process) (pay : Moment) (letters records : List DeliveryRecord) :
    duties p pay letters records = true ↔
    (∃ e, e ∈ letters ∧ Proper p e p.callId p.called pay) ∧
    (∀ id filed, p.suit = some (id,filed) → filed.earlier pay = true →
      ∃ e, e ∈ records ∧ Proper p e id filed pay) := by
  unfold duties joined
  cases p.suit with
  | none => simp [informed,List.any_eq_true,good_iff,Option.all]
  | some z =>
    obtain ⟨k,d⟩ := z
    cases h : d.earlier pay <;> simp [h,informed,List.any_eq_true,good_iff,Option.all]

inductive Test where | both | letterOnly
  deriving Repr, DecidableEq

def omission (v : Test) (p : Process) (t : Moment) (letters records : List DeliveryRecord) :=
  !(if v = .both then duties p t letters records else informed p t letters)

theorem missed (p : Process) (t : Moment) (letters records : List DeliveryRecord) :
    omission .both p t letters records = true ↔
    (¬ ∃ e, e ∈ letters ∧ Proper p e p.callId p.called t) ∨
    (∃ id f, p.suit = some (id,f) ∧ f.earlier t = true ∧
      ¬ ∃ e, e ∈ records ∧ Proper p e id f t) := by
  have neither (x y : Bool) : (!(x && y)) = true ↔ ¬ x = true ∨ ¬ y = true := by
    cases x <;> cases y <;> decide
  change (!(informed p t letters && joined p t records)) = true ↔ _
  rw [neither]
  unfold joined
  cases p.suit with
  | none => simp [Option.all,informed,List.any_eq_true,good_iff]
  | some z =>
    obtain ⟨k,d⟩ := z
    cases h : d.earlier t <;> simp [h,informed,Option.all,List.any_eq_true,good_iff,and_assoc]

inductive Path where | recourse | assigned
  deriving Repr, DecidableEq

inductive Policy where | usual | replacement (r : Path) | unresolved | denied
  deriving Repr, DecidableEq

def defaultRoute : Origin → Path
  | .security _ => .assigned
  | _ => .recourse

def route (o : Origin) : Policy → Option (Option Path)
  | .usual => some (some (defaultRoute o))
  | .replacement r => some (some r)
  | .unresolved => none
  | .denied => some none

theorem route_iff (o : Origin) (p : Policy) (r : Path) :
    route o p = some (some r) ↔
      (p = .usual ∧ ((r = .assigned ∧ ∃ b, o = .security b) ∨
        (r = .recourse ∧ ¬ ∃ b, o = .security b))) ∨ p = .replacement r := by
  cases o <;> cases p <;> cases r <;> simp [route,defaultRoute]

theorem exclusive (o : Origin) (p : Policy) (x y : Path)
    (a : route o p = some (some x)) (b : route o p = some (some y)) : x = y := by
  rw [a] at b; simp_all

def supported (p : Process) (t : Moment) (e : Item Delivery) :=
  let a := p.obligation
  let b := {a.debt with debtor:=a.additional}
  p.called.earlier e.time && e.time.through t && b.direct e && p.callId != e.uid &&
  a.effective && a.opened.through p.called && a.debt.debtor != a.debt.creditor &&
  a.additional != a.debt.debtor && a.additional != a.debt.creditor

theorem paid_iff (p : Process) (t : Moment) (e : Item Delivery) :
    supported p t e = true ↔ p.called.earlier e.time = true ∧ e.time.through t = true ∧
      Qualifies {p.obligation.debt with debtor:=p.obligation.additional} e ∧ p.callId ≠ e.uid ∧
      p.obligation.effective=true ∧ p.obligation.opened.through p.called=true ∧
      p.obligation.debt.debtor≠p.obligation.debt.creditor ∧
      p.obligation.additional≠p.obligation.debt.debtor ∧
      p.obligation.additional≠p.obligation.debt.creditor := by
  simp [supported,direct_iff,and_assoc]

end Dogma.Secondary.Warning
