import Dogma.UnderlyingGround




set_option autoImplicit false
namespace Dogma.Backing.UnderlyingGround
open Dogma.Backing.Main



structure Window where
  id : Key
  target : Bond
  first : Moment
  last : Moment
  deriving DecidableEq, Repr

def current (x : File) (w : Option Window) :=
  w.any (fun p => p.target == x.bond && x.cut.inside p.first p.last)

def Active (x : File) (w : Option Window) :=
  ∃ p, w = some p ∧ p.target = x.bond ∧ p.first.through x.cut = true ∧ x.cut.through p.last = true

theorem current_iff (x w) : current x w = true ↔ Active x w := by
  cases w <;> simp [current,Active,Option.any,Moment.inside]




structure Ban where
  order : Edict.Order
  paths : List Edict.Way
  complete : Bool
  causes : List Edict.Trigger
  deriving DecidableEq, Repr

def applies (x : File) (a : Ban) :=
  Edict.reaches .inForce x.bond a.order a.paths x.cut

def Applies (x : File) (a : Ban) :=
  Edict.PublicBar .inForce x.bond a.order a.paths x.cut

def DebtorCause (a : Ban) :=
  ∃ u ∈ a.causes, Edict.Responsible .debtor a.order u



def checked (x : File) (a : Ban) :=
  Edict.valid a.order && a.order.target == x.bond && x.start.through a.order.issued &&
  a.order.scope.lo == 0 && a.order.scope.hi == x.bond.units && a.complete &&
  a.paths.any (Edict.physical x.bond) &&
  (!applies x a || x.events.all (fun e =>
    !(x.bond.direct e && e.time.through x.cut && a.order.starts.through e.time)))

def Checked (x : File) (a : Ban) : Prop :=
  Edict.valid a.order = true ∧ a.order.target = x.bond ∧ x.start.through a.order.issued = true ∧
  a.order.scope.lo = 0 ∧ a.order.scope.hi = x.bond.units ∧ a.complete = true ∧
  (∃ p ∈ a.paths, p.promised = true ∧ Impediment.Meets x.bond false p.action) ∧
  (Applies x a → ∀ e ∈ x.events, ¬ (Qualifies x.bond e ∧ e.time.through x.cut = true ∧
     a.order.starts.through e.time = true))

theorem checked_iff (x a) : checked x a = true ↔ Checked x a := by
  have aux (b c : Bool) : (!b || c) = true ↔ (b = true → c = true) := by cases b <;> simp
  simp only [checked,Checked,Bool.and_eq_true,beq_iff_eq,aux,List.any_eq_true,
    Edict.physical,Impediment.means,applies,Applies,Edict.reach,
    List.all_eq_true, Bool.not_eq_true',←Bool.not_eq_true, direct_iff,and_assoc]

structure Restrictions where
  objection : Option Window := none
  interruption : Option Window := none
  ban : Option Ban := none
  deriving DecidableEq, Repr

def admissibleBan (x : File) : Option Ban → Bool
  | none => true
  | some a => checked x a

theorem admissibleBan_iff (x o) :
    admissibleBan x o = true ↔ ∀ a, o = some a → Checked x a := by
  cases o <;> simp [admissibleBan,checked_iff]

def situation (x : File) : Option Ban → Edict.Status
  | none => .unaffected
  | some a => Edict.ongoing .inForce .debtor x.bond a.order a.paths a.causes x.cut

def Forbidden (x : File) (o : Option Ban) := ∃ a, o = some a ∧ Applies x a
def Ceased (x : File) (o : Option Ban) := ∃ a, o = some a ∧ Applies x a ∧ ¬ DebtorCause a

theorem retained_iff (x o) : situation x o = .retained ↔
    ∃ a, o = some a ∧ Applies x a ∧ DebtorCause a := by
  cases o <;> simp [situation,Edict.debtorCause,Applies,DebtorCause]

theorem ceased_iff (x o) : situation x o = .ceased ↔ Ceased x o := by
  cases o <;> simp [situation,Edict.external,Ceased,Applies,DebtorCause]

theorem barred_iff (x o) : (situation x o).canShip = false ↔ Forbidden x o := by
  cases o with
  | none => simp [situation,Forbidden,Edict.Status.canShip]
  | some a => simp [situation,Edict.noPerformance,Forbidden,Applies]

theorem stillBound_iff (x o) : (situation x o).legal = true ↔ ¬ Ceased x o := by
  rw [←ceased_iff]
  cases o with
  | none => simp [situation,Edict.Status.canShip,Edict.Status.legal]
  | some a =>
    simp only [situation,Edict.ongoing]
    split <;> first | decide | (split <;> decide)

structure Limits where
  publicAct : Edict.Status
  stayed : Bool
  interrupted : Bool
  deriving DecidableEq, Repr

def limits (x : File) (r : Restrictions) : Limits :=
  ⟨situation x r.ban,current x r.objection,current x r.interruption⟩

def Accurate (x : File) (r : Restrictions) (z : Limits) :=
  (z.publicAct = .ceased ↔ Ceased x r.ban) ∧
  (z.publicAct = .retained ↔ ∃ a, r.ban = some a ∧ Applies x a ∧ DebtorCause a) ∧
  (z.publicAct = .unaffected ↔ ¬ Forbidden x r.ban) ∧
  (z.stayed = true ↔ Active x r.objection) ∧
  (z.interrupted = true ↔ Active x r.interruption)

theorem unaffected_iff (x o) : situation x o = .unaffected ↔ ¬ Forbidden x o := by
  rw [←barred_iff]
  cases o with
  | none => simp [situation,Edict.Status.canShip,Edict.Status.legal]
  | some a =>
    simp only [situation,Edict.ongoing]
    split <;> first | decide | (split <;> decide)

theorem limits_iff (x r z) : limits x r = z ↔ Accurate x r z := by
  simp only [Accurate,←ceased_iff,←retained_iff,←unaffected_iff,←current_iff]
  constructor
  · rintro rfl
    exact ⟨Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl⟩
  rintro ⟨c,h,u,s,t⟩
  have act : situation x r.ban = z.publicAct := by
    cases e : r.ban with
    | none => exact (u.mpr (by rw [e]; rfl)).symm
    | some a =>
      rw [e] at c h u
      simp only [situation,Edict.ongoing] at c h u ⊢
      split <;> simp_all
      split <;> simp_all
  have boolEq (p q : Bool) (h : p = true ↔ q = true) : q = p := by
    cases p <;> cases q <;> simp_all
  unfold limits
  rw [act,boolEq _ _ s,boolEq _ _ t]

inductive Stage where
  | outstanding
  | present
  | perform
  deriving DecidableEq, Repr

def gate (l : Limits) : Stage → Bool
  | .outstanding => l.publicAct.legal
  | .present => l.publicAct.canShip && !l.stayed
  | .perform => l.publicAct.canShip && !l.stayed && !l.interrupted

def Allowed (x : File) (r : Restrictions) : Stage → Prop
  | .outstanding => ¬ Ceased x r.ban
  | .present => ¬ Forbidden x r.ban ∧ ¬ Active x r.objection
  | .perform => ¬ Forbidden x r.ban ∧ ¬ Active x r.objection ∧ ¬ Active x r.interruption

theorem gate_iff (x r k) : gate (limits x r) k = true ↔ Allowed x r k := by
  cases k <;> simp only [gate,limits,Allowed,stillBound_iff,←barred_iff,←current_iff,
    Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true,and_assoc,Bool.not_eq_false]

end Dogma.Backing.UnderlyingGround
