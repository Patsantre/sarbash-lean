import Dogma.Earnest
set_option autoImplicit false
namespace Dogma.Earnest
inductive Secured where | price | goods | conclude deriving DecidableEq, Repr
inductive Reach where | obligation | contract deriving DecidableEq, Repr
inductive Definition where | ordinary | special deriving DecidableEq, Repr
inductive Instrument where | earnest | penalty deriving DecidableEq, Repr
inductive Status where | applies | excluded | unresolved | notAgreed deriving DecidableEq, Repr

structure Functions where
  inPrice : Nat
  evidence : Option Key
  giverAtRisk : Bool
  recipientAtRisk : Bool
  deriving Repr, DecidableEq
def effect (contract paid : Nat) (meaning : Finding) (preliminary : Bool) : Functions :=
  let yes := meaning==Finding.earnest && decide (0<paid)
  ⟨if preliminary || meaning==Finding.notPaid || meaning==Finding.outsidePrice then 0 else paid,
    if yes then some contract else none,yes,yes⟩
theorem ends (k n m x) :
    let z := effect k n m x
    z.giverAtRisk=z.recipientAtRisk ∧
    (z.evidence=some k ↔ m=.earnest ∧ 0<n) ∧
    (0<z.inPrice ↔ x=false ∧ m≠.notPaid ∧ m≠.outsidePrice ∧ 0<n) := by
  cases m <;> cases x <;> simp [effect] <;> omega
def began (v : Reach) (d : Secured) (z : Functions) (acted : Bool) :=
  acted || (decide (0<z.inPrice) && (v==Reach.contract || d==Secured.price))
theorem begins (v d z a) :
    began v d z a=true ↔ a=true ∨ (0<z.inPrice ∧ (v=.contract ∨ d=.price)) := by
  simp [began]

def preliminary (v : Definition) (choice : Instrument) (agreed : Bool) (specialLaw : Option Bool) :=
  if !agreed then Status.notAgreed
  else if choice=Instrument.penalty then .applies
  else if v=Definition.ordinary then .excluded
  else match specialLaw with
  | some true => .applies | some false => .excluded | none => .unresolved
theorem preliminary_iff (v a s) :
    preliminary v .earnest a s=.applies ↔ a=true ∧ v=.special ∧ s=some true := by
  cases v <;> cases a <;> cases s with
  | none => decide
  | some b => cases b <;> decide

inductive Instruction where | giveBack | towardPrice | other deriving DecidableEq, Repr
inductive Addition where | noDefault | returnMoney | useAsPayment deriving DecidableEq, Repr
def onSuccess (v : Addition) (pays : Bool) (text : Option Instruction) :=
  match text with
  | some a => some a
  | none => match v with
    | .noDefault => none
    | .returnMoney => some .giveBack
    | .useAsPayment => if pays then some .towardPrice else some .giveBack

def remaining (salePrice z : Nat) (v : Addition) (pays : Bool) (text : Option Instruction) :=
  match onSuccess v pays text with
  | some .towardPrice => some (salePrice-z)
  | some .giveBack => some salePrice
  | _ => none

theorem payment :
    effect 7 10 .earnest false=⟨10,some 7,true,true⟩ ∧
    effect 7 10 .earnest true=⟨0,some 7,true,true⟩ ∧
    effect 7 10 .advance false=⟨10,none,false,false⟩ ∧
    priorPrice 10 2 1=[2,90,10] ∧ priorPrice 10 1 1=[1,90,0] ∧
    began .obligation .goods (effect 7 10 .earnest false) false=false ∧
    began .obligation .price (effect 7 10 .earnest false) false=true ∧
    began .contract .goods (effect 7 10 .earnest false) false=true ∧
    preliminary .ordinary .earnest true (some true)=.excluded ∧
    preliminary .special .earnest true (some true)=.applies ∧
    preliminary .special .earnest true (some false)=.excluded ∧
    preliminary .special .earnest true none=.unresolved ∧
    preliminary .ordinary .penalty true (some true)=.applies ∧
    remaining 100 10 .noDefault true none=none ∧
    remaining 100 10 .returnMoney true none=some 100 ∧
    remaining 100 10 .useAsPayment true none=some 90 ∧
    remaining 100 10 .useAsPayment true (some .giveBack)=some 100 := by
  repeat' first | apply And.intro | rfl

def priorConclusion (law payer dispute : Nat) :=
  let allowed := if law=2 then none else some (law==1)
  let source := preliminary .special .earnest true allowed
  let addition := if payer=1 then Addition.useAsPayment else if dispute=1 then .noDefault else .returnMoney
  match source with
  | .applies =>
    let k := match onSuccess addition (payer==1) none with
      | some .towardPrice => 1 | some .giveBack => 2 | some .other => 3 | none => 4
    [2,2,k]
  | .excluded => [3,0,3]
  | .unresolved => [4,0,0]
  | .notAgreed => []
end Dogma.Earnest
