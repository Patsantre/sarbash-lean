import Dogma.CommonRestraint





set_option autoImplicit false
namespace Dogma.RestraintDuty
open CommonFrame (Activity)

structure Window where
  starts : Moment
  ends : Moment
  place : Nat

structure Record where
  seen : Moment
  complete : Evidence
  acts : List (Item Activity)

def regular (b : Bond) (w : Window) :=
  b.conduct==.abstain && b.units==1 && b.debtor != b.creditor && w.starts.through w.ends
def Defined (b : Bond) (w : Window) :=
  b.conduct=.abstain ∧ b.units=1 ∧ b.debtor≠b.creditor ∧ w.starts.through w.ends=true
theorem regular_iff (b w) : regular b w=true ↔ Defined b w := by
  simp [regular,Defined,and_assoc]

def order (b : Bond) (w : Window) (d : Moment) :=
  if regular b w && d.inside w.starts w.ends then some b.answer else none
theorem prescribes (b w d r) : order b w d=some r ↔
    Defined b w ∧ w.starts.through d=true ∧ d.through w.ends=true ∧
      Owes b r.against r.byWhom r.conduct r.object r.quantity := by
  have q : b.answer=r ↔ Owes b r.against r.byWhom r.conduct r.object r.quantity := by
    cases r
    simp [Bond.answer,Owes,and_comm,and_assoc,and_left_comm]
  simp only [order,regular_iff,Bool.and_eq_true,Moment.inside]
  split <;> rename_i main <;> simp only [Bool.and_eq_true,regular_iff,Trace.ordered_iff] at main
  · have h := main
    rw [Option.some.injEq,q,and_iff_right h.1,and_iff_right h.2.1,and_iff_right h.2.2]
  · have h := main
    exact iff_of_false (by intro k; cases k) (fun k => h ⟨k.1,k.2.1,k.2.2.1⟩)

def breach (b : Bond) (w : Window) (r : Record) (x : Item Activity) :=
  x.what.actor==b.debtor && x.what.object==b.object && x.what.place==w.place &&
    x.time.inside w.starts w.ends && x.time.through r.seen
def Violation (b : Bond) (w : Window) (r : Record) :=
  ∃ x∈r.acts,x.what.actor=b.debtor ∧ x.what.object=b.object ∧ x.what.place=w.place ∧
    w.starts.through x.time=true ∧ x.time.through w.ends=true ∧ x.time.through r.seen=true
theorem breach_iff (b w) (r : Record) :
    r.acts.any (breach b w r)=true ↔ Violation b w r := by
  simp [breach,Violation,Moment.inside,and_assoc,List.any_eq_true]

def stage (b : Bond) (w : Window) (r : Record) :=
  if r.acts.any (breach b w r) then Shop.State.violation
  else if r.seen.earlier w.starts then .upcoming
  else if r.complete != .yes then .incompleteData
  else if r.seen.earlier w.ends then .stillRunning
  else .completed

def Finding (b : Bond) (w : Window) (r : Record) : Shop.State → Prop
  | .violation => Violation b w r
  | .upcoming => ¬Violation b w r ∧ r.seen.earlier w.starts=true
  | .incompleteData => ¬Violation b w r ∧ w.starts.through r.seen=true ∧ r.complete≠.yes
  | .stillRunning => ¬Violation b w r ∧ w.starts.through r.seen=true ∧
      r.complete=.yes ∧ r.seen.earlier w.ends=true
  | .completed => ¬Violation b w r ∧ w.starts.through r.seen=true ∧
      r.complete=.yes ∧ w.ends.through r.seen=true

theorem stage_iff (b w r s) : stage b w r=s ↔ Finding b w r s := by
  have t (u v : Moment) : u.through v=true ↔ v.earlier u=false := by
    rw [Moment.through_iff, ←Bool.not_eq_true, Moment.before_iff]
    omega
  have c : (r.complete != .yes)=false ↔ r.complete=.yes := by simp
  have n : (r.complete != .yes)=true ↔ r.complete≠.yes := by simp
  cases s <;> simp only [stage,Finding,←breach_iff,t,←n,←c] <;>
    cases r.acts.any (breach b w r) <;> cases r.seen.earlier w.starts <;>
    cases (r.complete != .yes) <;> cases r.seen.earlier w.ends <;> simp

def assess (b : Bond) (w : Window) (r : Record) :=
  if regular b w && Trace.ordered r.acts then some (stage b w r) else none
theorem assess_iff (b w r s) : assess b w r=some s ↔
    Defined b w ∧ Trace.Admissible r.acts ∧ Finding b w r s := by
  simp only [assess,Bool.and_eq_true,regular_iff,Trace.ordered_iff]
  split <;> rename_i main <;> simp only [Bool.and_eq_true,regular_iff,Trace.ordered_iff] at main
  · have h := main
    rw [Option.some.injEq,stage_iff,and_iff_right h.1,and_iff_right h.2]
  · have h := main
    exact iff_of_false (by intro k; cases k) (fun k => h ⟨k.1,k.2.1⟩)

theorem positive {b w r} (h : assess b w r=some .violation) :
    ∃ x ∈ r.acts, order b w x.time=some b.answer ∧
      x.what.actor=b.debtor ∧ x.what.object=b.object ∧ x.what.place=w.place ∧
      x.time.through r.seen=true := by
  obtain ⟨good,_,v⟩ := (assess_iff ..).mp h
  obtain ⟨x,m,a,o,p,t,u,g⟩ := v
  exact ⟨x,m,(prescribes ..).mpr ⟨good,t,u,rfl,rfl,rfl,rfl,rfl⟩,a,o,p,g⟩
end Dogma.RestraintDuty
