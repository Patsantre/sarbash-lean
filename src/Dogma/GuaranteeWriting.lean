import Dogma.GuaranteeTriangle
import Dogma.PersonalBond



set_option autoImplicit false
namespace Dogma.Guarantee
open Obligations.IndependentGuarantee

inductive Protocol where | law | custom | pact deriving Repr, DecidableEq
structure Channel where
  medium : Medium
  content : Bool
  source : Option Person
  sameText : Bool
  verifiableBy : List Protocol

def written (p : Person) (c : Channel) :=
  c.medium != .oral && c.content && c.source == some p && c.sameText && !c.verifiableBy.isEmpty

theorem written_iff (p c) : written p c=true ↔
    c.medium≠.oral ∧ c.content=true ∧ c.source=some p ∧ c.sameText=true ∧
    ∃ method, method ∈ c.verifiableBy := by
  cases z : c.verifiableBy with
  | nil => simp [written,z,List.isEmpty]
  | cons a as =>
    have ex : ∃ m, m ∈ (a::as) := ⟨a,List.mem_cons_self _ _⟩
    simp only [written,z,List.isEmpty,ex,Bool.and_eq_true,bne_iff_ne,
      beq_iff_eq,Bool.not_false,true_and,and_true,and_assoc]

def telegram : Channel := ⟨.electronic,true,some 3,true,[.pact]⟩

theorem wire :
    written 3 telegram=true ∧ written 3 {telegram with medium:=.paper}=true ∧
    written 3 {telegram with sameText:=false}=false ∧ written 3 {telegram with source:=none}=false ∧
    written 3 {telegram with verifiableBy:=[]}=false ∧ written 3 {telegram with source:=some 4}=false ∧
    written 3 {telegram with medium:=.oral}=false ∧ written 3 {telegram with content:=false}=false := by
  repeat' first | apply And.intro | rfl

inductive Field where | guarantor | date | principal | beneficiary | debt | sum | term | event
  deriving Repr, DecidableEq
inductive Clarity where | missing | unclear | clear deriving Repr, DecidableEq
def fields := [Field.guarantor,.date,.principal,.beneficiary,.debt,.sum,.term,.event]
def provided (strong : Bool) (v : Field → Clarity) :=
  fields.all fun x => if strong then v x == .clear else v x != .missing

theorem listed (f : Field) : f ∈ fields := by cases f <;> simp [fields]

theorem sufficient (strong v) :
    provided strong v=true ↔ ∀ x, if strong then v x=.clear else v x≠.missing := by
  cases strong <;> simp [provided,List.all_eq_true,listed]

def dropField (f : Field) (k : Clarity) := fun x => if x=f then k else Clarity.clear

theorem omitted (f) : provided true (dropField f .missing)=false ∧
    provided false (dropField f .missing)=false := by
  cases f <;> decide

theorem vague (f) : provided true (dropField f .unclear)=false ∧
    provided false (dropField f .unclear)=true := by
  cases f <;> decide

def bankDoc : Document Key Person where
  id := 5
  issuerKind := .bank
  writing := ⟨.paper,true,some 3⟩
  issueDate := some 1
  principal := some 2
  beneficiary := some 1
  guarantor := some 3
  secured := some 11
  subject := .money 1
  quantity := some (.fixed 400)
  validity := some {expiry:=.dated 20}
  callEvent := some 14

def omit (d : Document Key Person) : Field → Document Key Person
  | .guarantor => {d with guarantor:=none}
  | .date => {d with issueDate:=none}
  | .principal => {d with principal:=none}
  | .beneficiary => {d with beneficiary:=none}
  | .debt => {d with secured:=none}
  | .sum => {d with quantity:=none}
  | .term => {d with validity:=none}
  | .event => {d with callEvent:=none}

def reason : Field → Issue
  | .guarantor => .issuerUnknown | .date => .issueDate | .principal => .principal
  | .beneficiary => .beneficiary | .debt => .securedDuty | .sum => .quantityClause
  | .term => .duration | .event => .callEvent

theorem missing_one (x) : (omit bankDoc x).review = .error (reason x) := by cases x <;> rfl




def report (d : Document Key Person) :=
  match d.review with
  | .error e =>
    let z := match e with
      | .issuerUnknown => 1 | .issueDate => 2 | .principal => 3
      | .beneficiary => 4 | .securedDuty => 5 | .quantityClause => 6
      | .duration => 7 | .callEvent => 8 | .partiesCoincide => 9
      | _ => 99
    [0,z,0]
  | .ok (.independent t) =>
    let reverse := match t.validity.expiry with
      | .dated day => decide (day<t.issued)
      | _ => false
    if reverse then [0,11,0]
    else if t.callEvent==14 then
      match Settlement.resolve silent 16 t.quantity with
      | some n => [1,0,n]
      | none => [1,12,0]
    else [1,0,0]
  | _ => [0,100,0]

def changed (k : Nat) :=
  if k=0 then bankDoc
  else if k=9 then {bankDoc with principal:=some 1}
  else if k=10 then {bankDoc with callEvent:=some 17}
  else omit bankDoc (fields.getD (k-1) .event)

def medium : Nat → Medium | 0 => .oral | 1 => .paper | _ => .electronic
def channel (m : Nat) (clear auth : Bool) :=
  let d := {bankDoc with writing:=⟨medium m,clear,if auth then some 3 else none⟩}
  match d.review with
  | .error .writing => [2,0]
  | .error .issuerUnverified => [3,0]
  | .ok (.independent _) => [1,400]
  | _ => [4,0]

theorem gate (m clear auth) :
    channel m clear auth = [1,400] ↔ medium m ≠ .oral ∧ clear=true ∧ auth=true := by
  cases m with
  | zero => cases clear <;> cases auth <;> decide
  | succ m => cases m with
    | zero => cases clear <;> cases auth <;> decide
    | succ m =>
      change channel 2 clear auth = [1,400] ↔ medium 2 ≠ .oral ∧ clear=true ∧ auth=true
      cases clear <;> cases auth <;> decide

theorem names :
    report bankDoc=[1,0,400] ∧ report (changed 9)=[0,9,0] ∧ report (changed 10)=[1,0,0] ∧
    report {bankDoc with issueDate:=some 21}=[0,11,0] ∧
    report {bankDoc with quantity:=some (.observed 7)}=[1,12,0] ∧
    report {bankDoc with quantity:=some (.fixed 0)}=[1,0,0] ∧
    (omit bankDoc .beneficiary).review=.error .beneficiary ∧
    report (omit bankDoc .term)=[0,7,0] := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee
