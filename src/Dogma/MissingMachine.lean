import Dogma.ProductionPlan



set_option autoImplicit false
namespace Dogma.Injury.Production.Supply
open Obligations.Damages (Trading)
open Plan
inductive Need where | machine | material (id : Key) deriving DecidableEq, Repr
structure File where
  job : Slot
  duty : Bond
  due : Moment
  missing : Need
  delivery : List (Item Delivery)
  exhaustive : Bool
  inputs : Bool
  pact : List Pact
  equipment : List Asset
  switches : List Moment
  complete : Bool
  ordinary : Trading
  tradeKnown : Moment
  seen : Moment
  deriving DecidableEq

def good (f : File) :=
  let b := f.duty
  b.creditor==f.job.customer && b.creditor != b.debtor && b.units==1 &&
    b.conduct==Mode.doAct && f.due==f.job.start &&
    f.job.start.earlier f.job.stop && f.job.stop.through f.seen &&
    f.inputs && f.exhaustive && Trace.ordered f.delivery &&
    match f.missing with
    | .machine => b.object==Object.thing f.job.equipment
    | .material i => b.object==Object.thing i && i != f.job.equipment

def full (f : File) :=
  f.complete && f.pact.all (fun x => x.accepted && x.signed.through x.known &&
      x.known.through f.seen && x.signed.earlier x.expires) &&
    f.equipment.all (fun x => x.accepted && x.known.through f.seen &&
      x.fromTime.earlier x.untilTime)

def included (f : File) : Asset :=
  ⟨f.job.customer,f.job.equipment,f.due,f.job.stop,true,f.seen,true⟩

def resources (f : File) :=
  match f.missing with
  | .material _ => f.equipment
  | .machine => included f::f.equipment

def lacks (f : File) :=
  full f && gap f.seen f.pact f.equipment f.job f.job.start

def difference (f : File) :=
  match f.missing with
  | .material _ => true
  | .machine => lacks f

def loss (f : File) :=
  if good f && volume f.duty f.due f.delivery==0 && difference f &&
      f.tradeKnown.through f.seen &&
      run f.seen f.pact (resources f) f.job f.switches then some f.ordinary.shortfall
  else none

theorem occasion (f n) : loss f=some n ↔
    good f=true ∧ Received f.duty f.due f.delivery 0 ∧ difference f=true ∧
    f.tradeKnown.through f.seen=true ∧ Covers f.seen f.pact (resources f) f.job f.switches ∧
    Value.reaches f.ordinary n ∧ ∀ k, Value.reaches f.ordinary k → n≤k := by
  simp only [loss,Defects.if_result,Bool.and_eq_true,beq_iff_eq,received_iff,
    Option.some.injEq,covered,Value.exact,and_assoc]

theorem first (f) (h : good f=true) :
    capable f.job f.seen f.pact (included f::f.equipment)=true := by
  simp only [good,Bool.and_eq_true,beq_iff_eq,and_assoc] at h
  obtain ⟨_,_,_,_,t,g,u,_⟩ := h
  apply (source ..).mpr
  refine ⟨included f,List.mem_cons_self ..,g,u,?_,?_,rfl,rfl,?_,rfl,Or.inl rfl⟩ <;>
    simp [included,t,Moment.through_iff]

theorem contrasted (f n) (h : f.missing=.machine) (g : loss f=some n) :
    (∀ ms, ¬ Covers f.seen f.pact f.equipment f.job ms) ∧
    Covers f.seen f.pact (included f::f.equipment) f.job [] := by
  obtain ⟨a,_,q,_⟩ := (occasion ..).mp g
  simp only [difference,h,lacks,Bool.and_eq_true] at q
  exact ⟨excludes _ _ _ _ _ q.2,(covered ..).mp (first f a)⟩

theorem sound (f) (g : lacks f=true) :
    f.complete=true ∧
    (∀ d ∈ f.pact, d.accepted=true ∧ d.signed.through d.known=true ∧
      d.known.through f.seen=true ∧ d.signed.earlier d.expires=true) ∧
    ∀ m ∈ f.equipment, m.accepted=true ∧ m.known.through f.seen=true ∧
      m.fromTime.earlier m.untilTime=true := by
  have h := ((Bool.and_eq_true ..).mp g).1
  simpa only [full,Bool.and_eq_true,List.all_eq_true,and_assoc] using h

def visible (s : Moment) (xs : List (Item Delivery)) :=
  xs.filter (fun e => e.time.through s)

def atDate (f : File) := loss {f with delivery:=visible f.seen f.delivery}

theorem projection (f : File) (xs : List (Item Delivery))
    (h : visible f.seen xs=visible f.seen f.delivery) :
    atDate {f with delivery:=xs}=atDate f := by
  unfold atDate
  change loss {f with delivery:=visible f.seen xs}=_
  rw [h]

theorem strict (f : File) (h : ∀ e ∈ f.delivery, e.time.through f.seen=true) :
    atDate f=loss f := by
  have keep (xs) (k : ∀ e ∈ xs, (e : Item Delivery).time.through f.seen=true) :
      visible f.seen xs=xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have tail := ih (fun y p => k y (List.mem_cons_of_mem x p))
      have head := k x (List.mem_cons_self ..)
      unfold visible at *
      rw [List.filter_cons,head,if_pos rfl,tail]
  unfold atDate
  rw [keep _ h]

theorem raw (f i) (h : f.missing=.material i) (g : lacks f=true) :
    (∀ ms, ¬ Covers f.seen f.pact (resources f) f.job ms) ∧ loss f=none := by
  have absent : ∀ ms, ¬ Covers f.seen f.pact (resources f) f.job ms := by
    simp only [resources,h]
    exact excludes _ _ _ _ _ ((Bool.and_eq_true ..).mp g).2
  refine ⟨absent,?_⟩
  cases e : loss f with
  | none => rfl
  | some n => exact False.elim (absent _ ((occasion ..).mp e).2.2.2.2.1)

theorem onTime (f n) (d : Received f.duty f.due f.delivery n) (p : 0<n) : loss f=none := by
  simp [loss,(received_iff ..).mpr d,Nat.ne_of_gt p]
end Dogma.Injury.Production.Supply
