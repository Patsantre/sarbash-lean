import Dogma.Performance




set_option autoImplicit false
namespace Dogma.Forgiveness

structure Letter where
  debt : Key
  fromWhom : Person
  forWhom : Person
  harmsRights : Bool
  deriving Repr, DecidableEq

structure Rejection where
  letter : Key
  fromWhom : Person
  forWhom : Person
  deriving Repr, DecidableEq

structure File where
  message : Item Letter
  delivery : Option Moment
  limit : Moment
  mailed : List (Item Rejection)
  deriving Repr, DecidableEq

def address (b : Bond) (f : File) :=
  f.message.deal == b.deal && f.message.what.debt == b.key &&
    f.message.what.fromWhom == b.creditor && f.message.what.forWhom == b.debtor &&
    b.debtor != b.creditor

def replies (b : Bond) (f : File) (e : Item Rejection) :=
  e.deal == b.deal && e.what.letter == f.message.uid &&
  e.what.fromWhom == b.debtor && e.what.forWhom == b.creditor

def acts (b : Bond) (f : File) (t : Moment) :=
  (f.mailed.filter (fun e => e.time.through t && replies b f e))

def proper (b : Bond) (f : File) (cut : Moment) :=
  address b f && Trace.ordered (acts b f cut) &&
    match f.delivery with
    | some t =>
        if t.through cut then f.message.time.earlier t && t.earlier f.limit &&
          (acts b f cut).all (fun e => e.uid != f.message.uid && t.earlier e.time)
        else (acts b f cut).isEmpty
    | none => (acts b f cut).isEmpty

def objects (b : Bond) (f : File) (cut : Moment) :=
  (acts b f cut).any (fun e => e.time.through f.limit)

def Timely (b : Bond) (f : File) (cut : Moment) :=
  ∃ e ∈ f.mailed, e.time.through cut = true ∧ e.deal = b.deal ∧ e.what.letter = f.message.uid ∧
    e.what.fromWhom = b.debtor ∧ e.what.forWhom = b.creditor ∧ e.time.through f.limit = true

theorem objects_iff (b : Bond) (f : File) (cut : Moment) :
    objects b f cut = true ↔ Timely b f cut := by
  simp [objects,Timely,acts,List.any_eq_true,List.mem_filter,replies,and_assoc]

inductive Finding where
  | unreceived
  | rightsHarmed
  | objected
  | pending (received : Moment)
  | discharged (since : Moment)
  deriving Repr, DecidableEq

def inspect (b : Bond) (f : File) (cut : Moment) (t : Moment) :=
  if !t.through cut then Finding.unreceived
  else if f.message.what.harmsRights then .rightsHarmed
  else if objects b f cut then .objected
  else if f.limit.earlier cut then .discharged t else .pending t

def review (b : Bond) (f : File) (cut : Moment) : Option Finding :=
  if proper b f cut then some ((f.delivery.map (inspect b f cut)).getD .unreceived) else none

def Effective (b : Bond) (f : File) (cut since : Moment) :=
  proper b f cut = true ∧ f.delivery = some since ∧ since.through cut = true ∧
  f.message.what.harmsRights = false ∧ ¬ Timely b f cut ∧ f.limit.earlier cut = true

theorem inspect_iff (b : Bond) (f : File) (cut t since : Moment) :
    inspect b f cut t = .discharged since ↔ t = since ∧ t.through cut = true ∧
      f.message.what.harmsRights = false ∧ ¬ Timely b f cut ∧ f.limit.earlier cut = true := by
  simp only [inspect,← objects_iff]
  cases t.through cut <;> cases f.message.what.harmsRights <;> cases objects b f cut <;>
    cases f.limit.earlier cut <;> simp

theorem review_iff (b : Bond) (f : File) (cut t : Moment) :
    review b f cut = some (.discharged t) ↔ Effective b f cut t := by
  unfold review Effective
  cases proper b f cut <;> cases f.delivery <;> simp [inspect_iff]
  intro h
  simp [h]

theorem participants (b : Bond) (f : File) (cut t : Moment) (h : Effective b f cut t) :
    f.message.deal = b.deal ∧ f.message.what.debt = b.key ∧
    f.message.what.fromWhom = b.creditor ∧ f.message.what.forWhom = b.debtor ∧
    f.message.time.earlier t = true ∧ t.earlier f.limit = true := by
  have p := h.1
  simp [proper,h.2.1,h.2.2.1,address] at p
  exact ⟨p.1.1.1.1.1.1,p.1.1.1.1.1.2,p.1.1.1.1.2,p.1.1.1.2,p.2.1.1,p.2.1.2⟩

end Dogma.Forgiveness
