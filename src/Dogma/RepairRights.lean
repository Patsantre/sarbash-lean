import Dogma.RepairShares




set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.Rights
open Billing (Order Cost View present)
open Shares (Units Part total covered)

structure Expense where
  cost : Cost
  pieces : Units
  deriving Repr,DecidableEq

structure Another where
  loss : Loss
  pieces : Units
  deriving Repr,DecidableEq

inductive Start where
  | placed
  | complete (rule : When) (event : Item Completion)
  deriving Repr,DecidableEq

structure Case where
  order : Order
  asOf : Moment
  starts : Start
  view : View
  expense : Option Expense
  others : List Another
  liable : Evidence

def unreplaced (x : Case) :=
  let c := x.order.c
  (prior c x.asOf).all fun e => !(c.q.debt.direct (creditedAs c.q.debt e))

theorem noReceipt (x) : unreplaced x=true ↔
    ∀ e∈x.order.c.history,e.time.through x.asOf=true →
      ¬Qualifies x.order.c.q.debt (creditedAs x.order.c.q.debt e) := by
  simp [unreplaced,prior,List.all_eq_true,List.mem_filter,← Bool.not_eq_true,direct_iff]

def supports (x : Case) :=
  unreplaced x && match x.starts with
  | .placed => Billing.legal x.order x.asOf
  | .complete r e => Billing.finished x.order r e x.asOf &&
      x.expense.all (fun (a : Expense) => a.cost.invoice.uid != e.uid &&
        (present a.cost x.asOf).all fun p => p.uid != e.uid)

def set (x : Case) (a : Expense) :=
  Billing.sound x.order a.cost x.asOf && EventKeys.distinct a.pieces &&
    a.pieces.length==Billing.net x.view a.cost x.asOf

def linked (x : Case) (a : Another) :=
  relevant (breach x.order.c) x.asOf a.loss && a.loss.currency==x.order.c.unit &&
    EventKeys.distinct a.pieces && a.pieces.length==a.loss.units

theorem charged (x a) : set x a=true ↔
    Billing.amount x.view x.order a.cost x.asOf=some a.pieces.length ∧
    EventKeys.Unique a.pieces := by
  simp [set,Billing.cost,Billing.sound_iff,Billing.net,EventKeys.distinct_iff]
  exact ⟨fun ⟨⟨h,p⟩,q⟩ => ⟨⟨h,q.symm⟩,p⟩,fun ⟨⟨h,q⟩,p⟩ => ⟨⟨h,p⟩,q.symm⟩⟩

theorem harm (x a) : linked x a=true ↔
    Interest (breach x.order.c) x.asOf a.loss ∧ a.loss.currency=x.order.c.unit ∧
    EventKeys.Unique a.pieces ∧ a.pieces.length=a.loss.units := by
  simp [linked,relevant_iff,EventKeys.distinct_iff,and_assoc]

def names (x : Case) :=
  let j := x.order
  let ks := x.others.map fun a => a.loss.id
  match x.expense with
  | none => j.c.q.debt.key::j.j.key::ks
  | some a => Billing.ids j a.cost ++ ks

def valid (x : Case) :=
  x.order.rule != Rule.synopsis && supports x &&
    EventKeys.distinct (names x) && x.expense.all (set x) && x.others.all (linked x)

def Valid (x : Case) :=
  x.order.rule≠Rule.synopsis ∧ supports x=true ∧ EventKeys.Unique (names x) ∧
    (∀ a,x.expense=some a →
      Billing.amount x.view x.order a.cost x.asOf=some a.pieces.length ∧
      EventKeys.Unique a.pieces) ∧
    ∀ a∈x.others,Interest (breach x.order.c) x.asOf a.loss ∧
      a.loss.currency=x.order.c.unit ∧ EventKeys.Unique a.pieces ∧ a.pieces.length=a.loss.units

theorem approved (x) : valid x=true ↔ Valid x := by
  cases h : x.expense <;> simp [valid,Valid,h,charged,harm,Option.all,
    EventKeys.distinct_iff,List.all_eq_true,and_assoc]



inductive Basis where | specific | general
  deriving DecidableEq,Repr
def costPart (u : Basis) (x : Case) (b : Bool) : List Part :=
  match x.expense with
  | none => []
  | some a => if u=.specific ∨ b=true then [⟨a.cost.claim,a.pieces⟩] else []

def portions (u : Basis) (x : Case) (b : Bool) :=
  costPart u x b ++ (if b then x.others.map (fun a => Part.mk a.loss.id a.pieces) else [])

def choices (u : Basis) (x : Case) :=
  if valid x then x.liable.options.map (fun b => (b,portions u x b)) else []

def Expected (u : Basis) (x : Case) (b : Bool) (d : Part) :=
  ((u=.specific ∨ b=true) ∧ ∃ a,x.expense=some a ∧ d=⟨a.cost.claim,a.pieces⟩) ∨
  (b=true ∧ ∃ a∈x.others,d=⟨a.loss.id,a.pieces⟩)

theorem choice (u x b l) : (b,l)∈choices u x ↔
    Valid x ∧ x.liable.allows b=true ∧ portions u x b=l := by
  cases h : valid x <;> simp [choices,←approved,h,List.mem_map,Evidence.option_iff]
  exact ⟨fun ⟨_,q,rfl,g⟩ => ⟨q,g⟩,fun ⟨q,g⟩ => ⟨b,q,rfl,g⟩⟩

theorem part (u x b d) : d∈portions u x b ↔ Expected u x b d := by
  have p (xs : List Another) :
      d∈xs.map (fun a => Part.mk a.loss.id a.pieces) ↔
        ∃ a∈xs,d=⟨a.loss.id,a.pieces⟩ := by
    rw [List.mem_map]
    exact ⟨fun ⟨y,h,g⟩ => ⟨y,h,g.symm⟩,fun ⟨y,h,g⟩ => ⟨y,h,g.symm⟩⟩
  cases e : x.expense <;> cases u <;> cases b <;>
    simp only [portions,Dogma.Joint.append,p,Expected,costPart,e,if_true,Bool.false_eq_true,if_false] <;> simp [p,@eq_comm Part _ d]

theorem component (u x b l n) (q : (b,l)∈choices u x) :
    n∈covered l ↔ ∃ d,Expected u x b d ∧ n∈d.pieces := by
  rw [←((choice ..).mp q).2.2,Shares.eligible]
  simp only [part]

def amounts (u : Basis) (x : Case) :=
  (choices u x).map fun z => (z.1,total z.2)

theorem values (u x b n) : (b,n)∈amounts u x ↔
    Valid x ∧ x.liable.allows b=true ∧ total (portions u x b)=n := by
  rw [amounts,List.mem_map]
  constructor
  · rintro ⟨⟨j,l⟩,h,g⟩
    obtain ⟨d,w,rfl⟩ := (choice ..).mp h
    cases g
    exact ⟨d,w,rfl⟩
  rintro ⟨d,w,rfl⟩
  exact ⟨(b,portions u x b),(choice ..).mpr ⟨d,w,rfl⟩,rfl⟩

end Dogma.Redress.Replacement.Repair.Rights
