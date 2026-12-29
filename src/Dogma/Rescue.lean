import Dogma.Origins



set_option autoImplicit false
namespace Dogma.Rescue

structure Promise where
  maker : Person
  thing : Key
  published : Moment
  amount : Nat
  deriving Repr, DecidableEq

structure Finding where
  finder : Person
  thing : Key
  found : Moment
  deriving Repr, DecidableEq

structure Care where
  keeper : Person
  animal : Key
  owner : Person
  started : Moment
  cost : Nat
  soughtPayment : Bool
  deriving Repr, DecidableEq

structure Reunion where
  animal : Key
  toWhom : Person
  returned : Moment
  deriving Repr, DecidableEq

structure File where
  deal : Deal
  announced : Option (Item Promise)
  discovered : Option Finding
  support : Option (Item Care)
  back : Option Reunion
  cutoff : Moment
  deriving Repr, DecidableEq

def binding (d : File) (p : Item Promise) :=
  p.deal == d.deal && p.time == p.what.published &&
  p.time.through d.cutoff && decide (p.what.amount > 0)

def Eligible (d : File) (p : Item Promise) : Prop :=
  p.deal = d.deal ∧ p.time = p.what.published ∧
  p.time.through d.cutoff = true ∧ p.what.amount > 0

theorem binding_iff (d : File) (p : Item Promise) :
    binding d p = true ↔ Eligible d p := by
  simp [binding,Eligible,and_assoc]

def promised (d : File) := d.announced.any (binding d)

def rewardDue (d : File) (p : Item Promise) (f : Finding) : Bool :=
  binding d p && f.thing == p.what.thing && p.time.earlier f.found &&
    f.found.through d.cutoff && f.finder != p.what.maker

def expenseDue (d : File) (c : Item Care) (r : Reunion) : Bool :=
  c.deal == d.deal && c.time == c.what.started && c.what.animal == r.animal &&
  r.toWhom == c.what.owner && c.time.earlier r.returned && r.returned.through d.cutoff &&
  c.what.keeper != c.what.owner && decide (0 < c.what.cost)

def reward (d : File) : Option Bond := do
  let p ← d.announced
  let f ← d.discovered
  if rewardDue d p f then
    some ⟨p.uid,d.deal,p.uid,.unilateral,p.what.maker,f.finder,.doAct,.money 1,p.what.amount⟩
  else none

def expenses (d : File) : Option Bond := do
  let c ← d.support
  let r ← d.back
  if expenseDue d c r then
    some ⟨c.uid,d.deal,c.uid,.statute,c.what.owner,c.what.keeper,.doAct,.money 1,c.what.cost⟩
  else none

def Earned (d : File) (b : Bond) : Prop :=
  ∃ p f, d.announced = some p ∧ d.discovered = some f ∧ Eligible d p ∧
  f.thing = p.what.thing ∧ p.time.earlier f.found = true ∧
  f.found.through d.cutoff = true ∧ f.finder ≠ p.what.maker ∧
  b = ⟨p.uid,d.deal,p.uid,.unilateral,p.what.maker,f.finder,.doAct,.money 1,p.what.amount⟩

def Costs (d : File) (b : Bond) : Prop :=
  ∃ c r, d.support = some c ∧ d.back = some r ∧
    c.deal = d.deal ∧ c.time = c.what.started ∧ c.what.animal = r.animal ∧
    r.toWhom = c.what.owner ∧ c.time.earlier r.returned = true ∧
    r.returned.through d.cutoff = true ∧ c.what.keeper ≠ c.what.owner ∧ 0 < c.what.cost ∧
    b = ⟨c.uid,d.deal,c.uid,.statute,c.what.owner,c.what.keeper,.doAct,.money 1,c.what.cost⟩

theorem reward_iff (d : File) (b : Bond) : reward d = some b ↔ Earned d b := by
  cases hp : d.announced <;> cases hf : d.discovered <;>
    simp [reward,Earned,hp,hf,rewardDue,binding_iff,and_assoc,eq_comm (a := b)]

theorem costs_iff (d : File) (b : Bond) : expenses d = some b ↔ Costs d b := by
  cases hc : d.support <;> cases hr : d.back <;>
    simp [expenses,Costs,hc,hr,expenseDue,and_assoc,eq_comm (a := b)]

theorem will_irrelevant (d : File) (c : Item Care) (intent : Bool) :
    expenses {d with support := some {c with what := {c.what with soughtPayment := intent}}} =
      expenses {d with support := some c} := by
  rfl

def owed (toPerson : Person) : Option Bond → Nat
  | none => 0
  | some b => if b.creditor == toPerson then b.units else 0

def together (toPerson : Person) (d : File) :=
  (owed toPerson (reward d),owed toPerson (expenses d))

def common (p : Person) : File :=
  ⟨7,some ⟨1,7,⟨1,1⟩,⟨20,2,⟨1,1⟩,30⟩⟩,some ⟨p,2,⟨3,1⟩⟩,
    some ⟨2,7,⟨3,2⟩,⟨p,2,20,⟨3,2⟩,8,false⟩⟩,
    some ⟨2,20,⟨6,1⟩⟩,⟨7,1⟩⟩

theorem no_mixing (p : Person) :
    together 10 (common p) = (if p = 10 then (30,8) else (0,0)) := by
  by_cases h : p = 10
  · subst p; rfl
  · by_cases k : p = 20
    · subst p; rfl
    · simp [together,owed,reward,expenses,rewardDue,binding,expenseDue,common,
        Moment.earlier,Moment.through,h,k]

theorem not_independent (xs : List Person) :
    (30,0) ∉ xs.map (fun p => together 10 (common p)) ∧
    (0,8) ∉ xs.map (fun p => together 10 (common p)) := by
  constructor <;> intro h <;> obtain ⟨p,_,eq⟩ := List.mem_map.mp h <;>
    rw [no_mixing] at eq <;> split at eq <;> contradiction

def different : File :=
  {common 10 with support := (common 11).support}

theorem old002 :
    [10,11].map (fun p => together 10 (common p)) = [(30,8),(0,0)] ∧
    together 10 different = (30,0) ∧ together 11 different = (0,8) ∧
    promised {(common 10) with cutoff := ⟨2,1⟩} = true ∧
    together 10 {common 10 with cutoff := ⟨2,1⟩} = (0,0) ∧
    together 10 {common 10 with cutoff := ⟨4,1⟩} = (30,0) ∧
    together 10 {common 10 with announced := none} = (0,8) ∧
    together 10 {common 10 with back := none} = (30,0) ∧
    together 10 {common 10 with discovered := some ⟨10,5,⟨3,1⟩⟩} = (0,8) ∧
    together 10 {common 10 with back := some ⟨2,30,⟨6,1⟩⟩} = (30,0) := by decide

end Dogma.Rescue
