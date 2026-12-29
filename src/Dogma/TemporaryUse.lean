import Dogma.SameObject
set_option autoImplicit false
namespace Dogma.Bilateral.Use

structure File where
  texts : List Agreement
  signatures : Origin.Assembly
  s : Agreement
  now : Moment
  events : List (Item Delivery)

def before (f : File) := f.events.filter fun e => e.time.through f.now
def right (f : File) :=
  chosen f.texts f.signatures f.s && f.s.made.through f.now &&
    Trace.ordered (before f) &&
    (before f).all (fun e => f.s.made.earlier e.time && e.uid != f.s.version)
def delivered (b : Bond) (e : Item Delivery) := b.direct e && e.what.units==1

inductive Held where
  | promised | mayUse | returnDue | returned (withinTime : Bool)
  deriving Repr, DecidableEq

def process (s : Agreement) (cut : Moment) : List (Item Delivery) → Option Held
  | [] => some .promised
  | [e] =>
    if delivered (outbound s) e && e.time.earlier s.untilTime then
      some (if cut.through s.untilTime then .mayUse else .returnDue)
    else none
  | [e,r] =>
    if delivered (outbound s) e && e.time.earlier s.untilTime && delivered (inbound s) r
    then some (.returned (r.time.through s.untilTime)) else none
  | _ => none

def inspect (f : File) :=
  if right f then process f.s f.now (before f) else none

theorem receipt_iff (b e) :
    delivered b e=true ↔ Qualifies b e ∧ e.what.units=1 := by
  simp [delivered,direct_iff]

theorem gate (b : Bool) (w : Option Held) (z : Held) :
    (if b then w else none)=some z ↔ b=true ∧ w=some z := by
  cases b <;> simp

theorem use_iff (f : File) :
    inspect f=some .mayUse ↔ right f=true ∧
    ∃ e, before f=[e] ∧ Qualifies (outbound f.s) e ∧ e.what.units=1 ∧
      e.time.earlier f.s.untilTime=true ∧ f.now.through f.s.untilTime=true := by
  unfold inspect
  match before f with
  | [] => simp [gate,process]
  | [e] =>
    cases t : f.now.through f.s.untilTime <;> simp [gate,process,t,receipt_iff,and_assoc]
  | [e,r] => simp [gate,process]
  | e::r::z::zs => simp [gate,process]

theorem waiting_iff (f : File) :
    inspect f=some .promised ↔ right f=true ∧ before f=[] := by
  unfold inspect
  match before f with
  | [] => simp [gate,process]
  | [e] => cases t : f.now.through f.s.untilTime <;> simp [gate,process,t]
  | [e,r] => simp [gate,process]
  | e::r::z::zs => simp [gate,process]

theorem overdue_iff (f : File) :
    inspect f=some .returnDue ↔ right f=true ∧
    ∃ e, before f=[e] ∧ Qualifies (outbound f.s) e ∧ e.what.units=1 ∧
      e.time.earlier f.s.untilTime=true ∧ f.now.through f.s.untilTime=false := by
  unfold inspect
  match before f with
  | [] => simp [gate,process]
  | [e] =>
    cases t : f.now.through f.s.untilTime <;> simp [gate,process,t,receipt_iff,and_assoc]
  | [e,r] => simp [gate,process]
  | e::r::z::zs => simp [gate,process]

theorem back_iff (f : File) (t : Bool) :
    inspect f=some (.returned t) ↔ right f=true ∧
    ∃ e r, before f=[e,r] ∧ Qualifies (outbound f.s) e ∧ e.what.units=1 ∧
      e.time.earlier f.s.untilTime=true ∧ Qualifies (inbound f.s) r ∧
      r.what.units=1 ∧ r.time.through f.s.untilTime=t := by
  unfold inspect
  match before f with
  | [] => simp [gate,process]
  | [e] => cases u : f.now.through f.s.untilTime <;> simp [gate,process,u]
  | [e,r] => simp [gate,process,receipt_iff,and_assoc]
  | e::r::z::zs => simp [gate,process]

theorem sameAsset {f t} (h : inspect f=some (.returned t)) :
    ∃ e r, before f=[e,r] ∧ e.what.object=.thing f.s.thing ∧
      r.what.object=e.what.object ∧ e.what.giver=f.s.owner ∧
      r.what.giver=f.s.user ∧ e.time.earlier r.time=true := by
  obtain ⟨q,e,r,j,m,_,_,n,_⟩ := (back_iff ..).mp h
  have order : Trace.ordered (before f)=true := (Bool.and_eq_true ..).mp
    ((Bool.and_eq_true ..).mp q).1 |>.2
  rw [j] at order
  simp [Trace.ordered] at order
  simp [Qualifies,Owes,outbound,inbound] at m n
  exact ⟨e,r,j,by simp_all,by simp_all,by simp_all,by simp_all,by simp_all⟩
end Dogma.Bilateral.Use
