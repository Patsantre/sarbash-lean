import Dogma.RegistrationBalance



set_option autoImplicit false
namespace Dogma.Deposit.Returned.Registration.Direct
open Mercy.Notice Ledger

structure Journal where
  f : File
  d : Contribution
  xs : Tape
  sale : Sale
  obstacle : Bool
  paid : List (Item Delivery)

inductive Service where
  | unknown
  | noLetter
  | notDelivered (m : Forgiveness.File) (limit : Nat)
  | delivered (m : Forgiveness.File) (limit : Nat)

def file (j : Journal) (m : Forgiveness.File) (n : Nat) : CaseFile :=
  ⟨j.f,j.d,j.xs,j.sale,j.obstacle,m,n,j.paid⟩

def ofFile (x : CaseFile) : Journal := ⟨x.f,x.d,x.xs,x.sale,x.obstacle,x.paid⟩

def later (j : Journal) (u : Moment) :=
  j.xs.all fun a => a.time.earlier u || (land a.what.move && u.earlier a.time)

def plain (j : Journal) (t : Moment) :=
  j.sale.refusal.isNone && j.xs.all (fun a => a.time.through t) &&
  EventKeys.distinct (movements j.d j.xs ++ j.paid.map Item.uid) &&
  Trace.ordered j.paid &&
  j.paid.all (fun e => e.time.through t && j.f.debt.direct e && later j e.time)

def dispatch (j : Journal) (t : Moment) (m : Forgiveness.File) (k : Nat) :=
  m.delivery.isNone && m.mailed.isEmpty && decide (0 < k ∧ k ≤ j.f.debt.units) &&
  EventKeys.distinct (jointKeys j.d j.xs m ++ j.paid.map Item.uid) &&
  later j m.message.time && m.message.time.through t &&
  j.paid.all (fun e => e.time != m.message.time) &&
  readAt .throughEnd j.f.debt m t == some .unreceived

def separate (j : Journal) (t : Moment) : Service → Bool
  | .noLetter => true
  | .notDelivered m k => dispatch j t m k
  | _ => false

def base (j : Journal) (t : Moment) :=
  measure j.f.debt.units 0 (volume j.f.debt t j.paid) 0

def calculate (j : Journal) (t : Moment) (s : Service) : Option Sheet :=
  match s with
  | .delivered m k => (inspect (file j m k) t).map Prod.snd
  | _ =>
    if separate j t s && check j.f j.d j.xs t == some (.out .buyer) && plain j t then
      some (base j t) else none

theorem kept (x : CaseFile) (t : Moment) :
    calculate (ofFile x) t (.delivered x.letter x.limit) =
    (inspect x t).map Prod.snd := rfl

theorem uncertain (j : Journal) (t : Moment) : calculate j t .unknown = none := rfl

def Regular (j : Journal) (t : Moment) : Prop :=
  j.sale.refusal = none ∧ (∀ a ∈ j.xs, a.time.through t = true) ∧
  EventKeys.Unique (movements j.d j.xs ++ j.paid.map Item.uid) ∧
  Trace.Admissible j.paid ∧
  ∀ e ∈ j.paid, e.time.through t = true ∧ Qualifies j.f.debt e ∧
    ∀ a ∈ j.xs, a.time.earlier e.time = true ∨
      (∃ k, a.what.move = .title k) ∧ e.time.earlier a.time = true

theorem regular_iff (j t) : plain j t = true ↔ Regular j t := by
  have b (m : Move) : land m = true ↔ ∃ k, m = .title k := by cases m <;> simp [land]
  simp only [plain,Regular,Bool.and_eq_true,Option.isNone_iff_eq_none,List.all_eq_true,
    EventKeys.distinct_iff,Trace.ordered_iff,direct_iff,later,Bool.or_eq_true,b,and_assoc]

def Cash (j : Journal) (t : Moment) (z : Sheet) : Prop :=
  z.forgiven = 0 ∧ z.received + z.stillDue = j.f.debt.units ∧
  z.received + z.excess = volume j.f.debt t j.paid ∧ (z.stillDue = 0 ∨ z.excess = 0)

theorem cash_iff (j t z) : base j t = z ↔ Cash j t z := by
  rw [base,arithmetic]
  simp [Accounting,Cash]
  omega

theorem plain_iff (j t s z) (h : separate j t s = true) :
    calculate j t s = some z ↔
    Accounted j.f j.d j.xs t (.out .buyer) ∧ Regular j t ∧ Cash j t z := by
  rw [← check_iff,← regular_iff,← cash_iff]
  cases s <;> simp only [separate] at h <;>
    simp [calculate,separate,h,and_assoc]

theorem consequences {j t s z} (h : separate j t s = true)
    (ok : calculate j t s = some z) :
    (∀ p, check j.f j.d j.xs t = some p → settled j.f p = 0) ∧
    (∀ a ∈ payments j.xs, ∀ e ∈ j.paid, a.time.earlier e.time = true) ∧
    z.forgiven = 0 ∧ z.stillDue = j.f.debt.units - volume j.f.debt t j.paid ∧
    z.excess = volume j.f.debt t j.paid - j.f.debt.units ∧
    (z.stillDue = 0 ↔ j.f.debt.units ≤ volume j.f.debt t j.paid) := by
  obtain ⟨a,r,g,p,q,d⟩ := (plain_iff _ _ _ _ h).mp ok
  refine ⟨?_,?_,g,by omega⟩
  · intro u hu
    rw [exclusive _ _ _ _ _ _ ((check_iff ..).mp hu) a]
    rfl
  · intro w hw e he
    have b := (r.2.2.2.2 e he).2.2 w (List.mem_filter.mp hw).1
    rcases b with l | ⟨⟨k,hk⟩,_⟩
    · exact l
    · have y := (List.mem_filter.mp hw).2
      simp [hk,withdrawal] at y

theorem not_served (j t m k) :
    dispatch j t m k = true ↔
      m.delivery = none ∧ m.mailed = [] ∧ 0 < k ∧ k ≤ j.f.debt.units ∧
      EventKeys.Unique (jointKeys j.d j.xs m ++ j.paid.map Item.uid) ∧
      later j m.message.time = true ∧ m.message.time.through t = true ∧
      (∀ e ∈ j.paid, e.time ≠ m.message.time) ∧
      readAt .throughEnd j.f.debt m t = some .unreceived := by
  have empty (xs : List (Item Forgiveness.Rejection)) : xs.isEmpty = true ↔ xs = [] := by
    cases xs <;> simp [List.isEmpty]
  simp only [dispatch,empty,Option.isNone_iff_eq_none,Bool.and_eq_true,beq_iff_eq,
    EventKeys.distinct_iff,List.all_eq_true,bne_iff_ne,decide_eq_true_eq,and_assoc]

theorem no_effect (j t m k) (h : dispatch j t m k = true) :
    calculate j t (.notDelivered m k) = calculate j t .noLetter := by
  simp [calculate,separate,h]

def demand (j : Journal) (t : Moment) (s : Service) := do
  let z ← calculate j t s
  if (strict j.f j.d j.xs t j.sale j.obstacle).any Balance.canDemand &&
    decide (0 < z.stillDue) then some z.stillDue else none

theorem demand_iff (j t s n) :
    demand j t s = some n ↔
      (strict j.f j.d j.xs t j.sale j.obstacle).any Balance.canDemand = true ∧
      0 < n ∧ ∃ z, calculate j t s = some z ∧ z.stillDue = n := by
  unfold demand
  cases calculate j t s with
  | none => simp
  | some z =>
    simp
    constructor
    · rintro ⟨⟨u,v⟩,rfl⟩; exact ⟨u,v,rfl⟩
    · rintro ⟨u,v,rfl⟩; exact ⟨⟨u,v⟩,rfl⟩

end Dogma.Deposit.Returned.Registration.Direct
