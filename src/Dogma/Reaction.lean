import Dogma.Reciprocal



set_option autoImplicit false
namespace Dogma.Exchange

inductive Remedy where | suspend | abandon
  deriving Repr, DecidableEq

structure Limits where
  mandatory : Option Nat := none
  agreed : Option Nat := none
  deriving Repr, DecidableEq

def ceiling (l : Limits) (usual : Nat) :=
  let chosen := l.agreed.getD usual
  match l.mandatory with
  | none => chosen
  | some n => min n chosen

theorem ceiling_iff (l : Limits) (usual n : Nat) :
    n ≤ ceiling l usual ↔ n ≤ l.agreed.getD usual ∧ ∀ k, l.mandatory = some k → n ≤ k := by
  cases h : l.mandatory <;> simp [ceiling,h] <;> omega

structure Rules where
  suspend : Limits := {}
  abandon : Limits := {}
  deriving Repr, DecidableEq

def cap (rules : Rules) : Remedy → Limits
  | .suspend => rules.suspend
  | .abandon => rules.abandon

structure Case where
  p : Pair
  due : Moment
  xs : List (Item Delivery)
  law : Rules := {}
  deriving Repr, DecidableEq

def available (a : Case) (who : Person) (r : Remedy) (now : Moment) (risk : Bool) :=
  let n := a.p.second.units
  pair a.p && who == a.p.second.debtor && Trace.ordered a.xs && decide (0 < a.p.first.units) &&
    decide (0 < n) && (volume a.p.second now a.xs == 0) && mayEnd true (decide (ceiling (cap a.law r) n < n))
      a.due now (volume a.p.first now a.xs != 0) risk

def Available (a : Case) (who : Person) (r : Remedy) (now : Moment) (risk : Bool) :=
  Linked a.p ∧ who = a.p.second.debtor ∧ Trace.Admissible a.xs ∧ 0 < a.p.first.units ∧
    0 < a.p.second.units ∧ Received a.p.second now a.xs 0 ∧
    a.p.second.units ≤ ceiling (cap a.law r) a.p.second.units ∧
      Received a.p.first now a.xs 0 ∧ (a.due.earlier now = true ∨ risk = true)

theorem available_iff (a : Case) (who : Person) (r : Remedy) (now : Moment) (risk : Bool) :
    available a who r now risk = true ↔ Available a who r now risk := by
  simp [available,Available,pair_iff,Trace.ordered_iff,may_iff,← received_iff,and_assoc]

structure Choice where
  action : Remedy
  declaration : Item Exit
  deriving Repr, DecidableEq



def distinctChoice (a : Case) (v : Choice) (t : Moment) :=
  (a.xs.filter fun x => x.time.through t).all fun x =>
    x.uid != v.declaration.uid && x.time != v.declaration.time

theorem distinctChoice_iff (a v t) : distinctChoice a v t = true ↔
    ∀ x ∈ a.xs, x.time.through t = true →
      x.uid ≠ v.declaration.uid ∧ x.time ≠ v.declaration.time := by
  simp [distinctChoice,List.all_eq_true,List.mem_filter]

def effective (a : Case) (v : Choice) (t : Moment) (riskKnownAtAct : Bool) :=
  directed a.p.second v.declaration t && distinctChoice a v t &&
    available a v.declaration.what.who v.action v.declaration.time riskKnownAtAct

theorem effective_iff (a : Case) (v : Choice) (t : Moment) (risk : Bool) :
    effective a v t risk = true ↔ v.declaration.deal = a.p.second.deal ∧
      v.declaration.what.debt = a.p.second.key ∧ v.declaration.what.who = a.p.second.debtor ∧
      v.declaration.what.toWhom = a.p.second.creditor ∧ v.declaration.time.through t = true ∧
      (∀ x ∈ a.xs, x.time.through t = true →
        x.uid ≠ v.declaration.uid ∧ x.time ≠ v.declaration.time) ∧
      Available a v.declaration.what.who v.action v.declaration.time risk := by
  simp [effective,directed_iff,distinctChoice_iff,available_iff,and_assoc]



inductive Status where | unchanged | reserved | dissolved
  deriving Repr, DecidableEq

def change (a : Case) (v : Option Choice) (t : Moment) (riskKnownAtAct : Bool) :=
  match v with
  | some e =>
    if effective a e t riskKnownAtAct then
      match e.action with
      | .abandon => Status.dissolved
      | .suspend => Status.reserved
    else .unchanged
  | none => .unchanged

theorem dissolved_iff (a : Case) (v : Option Choice) (t : Moment) (risk : Bool) :
    change a v t risk = .dissolved ↔
    ∃ e, v = some e ∧ e.action = .abandon ∧ effective a e t risk = true := by
  cases v with
  | none => simp [change]
  | some e => cases h : e.action <;> cases w : effective a e t risk <;> simp [change,h,w]

structure Accident where
  uniqueEquipment : Bool
  destroyed : Bool
  notReplaceableInTime : Bool
  knownToCustomer : Bool
  feared : Bool
  deriving Repr, DecidableEq

def apparent (x : Accident) :=
  x.uniqueEquipment && x.destroyed && x.notReplaceableInTime && x.knownToCustomer

theorem apparent_iff (x : Accident) : apparent x = true ↔ x.uniqueEquipment = true ∧
    x.destroyed = true ∧ x.notReplaceableInTime = true ∧ x.knownToCustomer = true := by
  simp [apparent,and_assoc]

def energy (l : Evidence) (p : Pair) (t : Moment) :=
  Evidence.conclude l.options (fun ban =>
    let limit : Limits := ⟨if ban then some 0 else none, some p.second.units⟩
    available ⟨p,⟨1,9⟩,[],{suspend:=limit}⟩ p.second.debtor .suspend t false)

theorem energy_iff (l : Evidence) (p : Pair) (t : Moment) (b : Bool) :
    (energy l p t).allows b = true ↔ ∃ ban, l.allows ban = true ∧
    available ⟨p,⟨1,9⟩,[],{suspend:=⟨if ban then some 0 else none,some p.second.units⟩}⟩
      p.second.debtor .suspend t false = b := by
  simp [energy,Evidence.conclude_iff,Evidence.option_iff]

end Dogma.Exchange
