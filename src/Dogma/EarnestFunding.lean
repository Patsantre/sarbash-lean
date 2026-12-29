import Dogma.EarnestPreliminary



set_option autoImplicit false
namespace Dogma.Earnest.Preliminary
structure Clause where
  text : Key
  security : Key × Key
  plan : Plan
  payer : Person
  recipient : Person
  amount : Nat
  coin : Key
  ifSuccess : Option Instruction
  deriving DecidableEq
structure Approval where
  clause : Clause
  byWhom : Person
  empowered : Bool
  made : Moment
structure Record where
  promise : File
  clause : Clause
  marks : List Approval
  binding : Moment
  lawAllows : Option Bool

def parties (c : Clause) :=
  let p := c.plan.sale
  (c.payer==p.buyer && c.recipient==p.seller) || (c.payer==p.seller && c.recipient==p.buyer)
def assents (x : Record) (p : Person) :=
  x.marks.any fun a => a.clause==x.clause && a.byWhom==p && a.empowered &&
    a.made.through x.binding
def binds (x : Record) (t : Moment) :=
  let c := x.clause
  c.plan==x.promise.plan && x.promise.start.through x.binding &&
    x.binding.through x.promise.plan.last && x.binding.through t &&
    parties c && decide (0<c.amount) &&
    (c.security==(c.plan.left,c.plan.right) && c.text != c.plan.left && c.text != c.plan.right) &&
    assents x c.payer && assents x c.recipient

def Assents (x : Record) (p : Person) :=
  ∃ a ∈ x.marks,a.clause=x.clause ∧ a.byWhom=p ∧ a.empowered=true ∧
    a.made.through x.binding=true
theorem binds_iff (x t) : binds x t=true ↔
    x.clause.plan=x.promise.plan ∧ x.promise.start.through x.binding=true ∧
    x.binding.through x.promise.plan.last=true ∧ x.binding.through t=true ∧
    parties x.clause=true ∧ 0<x.clause.amount ∧
    x.clause.security=(x.clause.plan.left,x.clause.plan.right) ∧
    x.clause.text≠x.clause.plan.left ∧ x.clause.text≠x.clause.plan.right ∧
    Assents x x.clause.payer ∧ Assents x x.clause.recipient := by
  simp [binds,assents,Assents,List.any_eq_true,and_assoc]

def status (x : Record) (v : Definition) (t : Moment) :=
  if agreed x.promise t then some (preliminary v .earnest (binds x t) x.lawAllows) else none
theorem admissible_iff (x v t) : status x v t=some .applies ↔
    agreed x.promise t=true ∧ binds x t=true ∧ v=.special ∧ x.lawAllows=some true := by
  simp [status,preliminary_iff,and_assoc]
theorem distinction (x t) (h : agreed x.promise t=true) (b : binds x t=true) :
    status x .ordinary t=some .excluded ∧
    status {x with lawAllows:=some false} .special t=some .excluded ∧
    status {x with lawAllows:=none} .special t=some .unresolved ∧
    status {x with lawAllows:=some true} .special t=some .applies := by
  have eq (s) : binds {x with lawAllows:=s} t=binds x t := rfl
  simp [status,eq,h,b,preliminary]

def paid (x : Record) (e : Item Delivery) (t : Moment) :=
  let c := x.clause
  e.deal==c.plan.id && e.what.forKey==c.text &&
  e.what.giver==c.payer && e.what.recipient==c.recipient && e.what.units==c.amount &&
  e.what.object==.money c.coin && x.binding.through e.time &&
  e.time.through c.plan.last && e.time.through t

theorem paid_iff (x e t) : paid x e t=true ↔
    e.deal=x.clause.plan.id ∧ e.what.forKey=x.clause.text ∧
    e.what.giver=x.clause.payer ∧ e.what.recipient=x.clause.recipient ∧
    e.what.units=x.clause.amount ∧ e.what.object=.money x.clause.coin ∧
    x.binding.through e.time=true ∧ e.time.through x.clause.plan.last=true ∧
    e.time.through t=true := by simp [paid,and_assoc]

def placed (x : Record) (v : Definition) (e : Item Delivery) (t : Moment) :=
  if status x v t==some .applies && paid x e t
    then some (effect x.promise.plan.id e.what.units .earnest true)
  else none

theorem functions (x v e t z) : placed x v e t=some z ↔
    agreed x.promise t=true ∧ binds x t=true ∧ v=.special ∧ x.lawAllows=some true ∧
    paid x e t=true ∧ z=⟨0,some x.promise.plan.id,true,true⟩ := by
  by_cases h : status x v t=some .applies ∧ paid x e t=true
  · obtain ⟨a,b,c,d⟩ := (admissible_iff ..).mp h.1
    have n : 0<e.what.units := by
      rw [((paid_iff ..).mp h.2).2.2.2.2.1]
      exact ((binds_iff ..).mp b).2.2.2.2.2.1
    subst v
    simp [placed,h.1,h.2,a,b,d,effect,n,eq_comm (a:=z)]
  · simp only [placed,Bool.and_eq_true,beq_iff_eq,if_neg h]
    constructor
    · intro q;contradiction
    · rintro ⟨a,b,c,d,f,_⟩
      exact False.elim (h ⟨(admissible_iff ..).mpr ⟨a,b,c,d⟩,f⟩)
end Dogma.Earnest.Preliminary
