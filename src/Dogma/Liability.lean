import Dogma.CeilingReview
set_option autoImplicit false
namespace Dogma.Redress.Fault

structure Finding where
  atTime : Moment
  fact : Evidence
  deriving DecidableEq, Repr
def visible (x : Finding) (asOf : Moment) :=
  if x.atTime.through asOf then x.fact else .unknown
def locked (ends : Option Moment) (t : Moment) := ends.any (·.through t)
def record (ends : Option Moment) (t : Moment) :=
  match ends with | some d => if d.through t then d else t | none => t

theorem known (x d t) : visible x (record (some d) t)=.yes ↔
    x.atTime.through d=true ∧ x.atTime.through t=true ∧ x.fact=.yes := by
  have v (y) : visible x y=.yes ↔ x.atTime.through y=true ∧ x.fact=.yes := by
    cases q : x.atTime.through y <;> simp [visible,q]
  simp only [v,record,Moment.through_iff]
  split
  · exact ⟨fun h => ⟨h.1,by have := h.1; omega,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  exact ⟨fun h => ⟨by have := h.1; omega,h⟩,fun h => h.2⟩

structure Review where
  diligence : Finding
  allMeasures : Finding
  deriving Repr, DecidableEq
def care (r : Review) (t : Moment) :=
  let a := visible r.diligence t
  let b := visible r.allMeasures t
  if a==.conflict || b==.conflict then Evidence.conflict
  else if a==.no || b==.no then .no
  else if a==.yes && b==.yes then .yes else .unknown

theorem proper (r t) : care r t=.yes ↔
    visible r.diligence t=.yes ∧ visible r.allMeasures t=.yes := by
  unfold care
  cases visible r.diligence t <;> cases visible r.allMeasures t <;> decide

inductive Cause where | supplier | shortage | funds | external | excluded (why : Key)
  deriving DecidableEq, Repr
structure Event where
  obligation : Key
  deal : Deal
  cause : Cause
  start : Moment
  stop : Option Moment
  extraordinary : Finding
  unavoidable : Finding
  makesImpossible : Finding
  beyond : Finding
  deriving DecidableEq, Repr
inductive Strength where | text | addedControl deriving DecidableEq, Repr

def force (v : Strength) (i : Incident) (t : Moment) (e : Event) :=
  e.deal==i.debt.deal && e.obligation==i.debt.key && e.cause==Cause.external &&
  e.start.through i.event && e.stop.all (i.event.earlier ·) &&
  visible e.extraordinary t==.yes && visible e.unavoidable t==.yes &&
  visible e.makesImpossible t==.yes && (v==.text || visible e.beyond t==.yes)

theorem force_iff (v i t e) : force v i t e=true ↔
    e.deal=i.debt.deal ∧ e.obligation=i.debt.key ∧ e.cause=.external ∧
    e.start.through i.event=true ∧ (∀ d, e.stop=some d → i.event.earlier d=true) ∧
    visible e.extraordinary t=.yes ∧ visible e.unavoidable t=.yes ∧
    visible e.makesImpossible t=.yes ∧ (v=.text ∨ visible e.beyond t=.yes) := by
  cases h : e.stop <;> simp [force,h,Option.all,and_assoc]

theorem ordinary (v i t e) (n : e.cause≠.external) : force v i t e=false := by simp [force,n]
theorem additional (i t e) :
    force .addedControl i t e=true ↔ force .text i t e=true ∧ visible e.beyond t=.yes := by
  simp [force,and_assoc]

inductive Degree where | simple | gross | deliberate deriving Repr, DecidableEq
inductive Standard where | fault | risk | grave deriving Repr, DecidableEq
inductive View where | business | status deriving Repr, DecidableEq
inductive Basis where
  | general | statute (s : Key) (under : Standard) | pact (id : Key) (under : Standard)
  deriving Repr, DecidableEq
inductive Stored where | loss | shortage | damage | unrelated deriving Repr, DecidableEq
structure Facts where
  businessPerson : Bool
  inBusiness : Bool
  pickup : Option Moment
  stored : Stored
  basis : Basis
  deriving Repr, DecidableEq

def storage (a : Facts) (t : Moment) := a.stored != Stored.unrelated && a.pickup.any (·.through t)

def standard (v : View) (a : Facts) (t : Moment) :=
  match a.basis with
  | .statute _ r | .pact _ r => r
  | .general =>
    if storage a t then Standard.grave
    else if (if v==View.business then a.inBusiness else a.businessPerson) then .risk else .fault

theorem store_iff (v a t) (h : a.basis=.general) : standard v a t=.grave ↔
    a.stored≠.unrelated ∧ ∃ d, a.pickup=some d ∧ d.through t=true := by
  have k : standard v a t=.grave ↔ storage a t=true := by
    simp only [standard,h]
    cases storage a t <;> cases v <;> cases a.inBusiness <;> cases a.businessPerson <;> decide
  rw [k]
  cases e : a.pickup <;> simp [storage,e,Option.any]

theorem personal (a t) (h : a.basis=.general) (p : storage a t=false)
    (x : a.businessPerson=true) (z : a.inBusiness=false) :
    standard .business a t=.fault ∧ standard .status a t=.risk := by
  simp [standard,h,p,x,z]
theorem exception (a : Facts) (t s k v) :
    standard v {a with basis:=.statute k s} t=s ∧ standard v {a with basis:=.pact k s} t=s :=
  ⟨rfl,rfl⟩
end Dogma.Redress.Fault
