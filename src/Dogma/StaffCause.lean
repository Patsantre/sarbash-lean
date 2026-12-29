import Dogma.StaffPath



set_option autoImplicit false
namespace Dogma.Redress.Actors.Tasks.Cause

structure Report where
  stated : Entry
  outcome : Incident
  why : Fault.Finding
  deriving Repr, DecidableEq

structure Row where
  event : Entry
  finding : Option Report
  deriving Repr, DecidableEq

def confirm (i : Incident) (t : Moment) (x : Row) :=
  match x.finding with
  | none => Evidence.unknown
  | some r =>
    if r.stated==x.event && r.outcome==i && i.event.through r.why.atTime
      then Fault.visible r.why t else .unknown

def Proof (i : Incident) (t : Moment) (x : Row) :=
  ∃ r,x.finding=some r ∧ r.stated=x.event ∧ r.outcome=i ∧
    i.event.through r.why.atTime=true ∧ r.why.atTime.through t=true ∧ r.why.fact=.yes

theorem stated (i t x) : confirm i t x=.yes ↔ Proof i t x := by
  cases h : x.finding with
  | none => simp [confirm,h,Proof]
  | some r =>
    simp only [confirm,h,Proof,Fault.visible,Bool.and_eq_true,beq_iff_eq]
    split
    · split <;> simp_all [and_assoc]
    · simp_all [and_assoc]

def caused (v : Scope) (a : Register) (i : Incident) (t : Moment) (x : Row) :=
  if !i.event.through t then Evidence.unknown
  else if (i.kind==Breach.missing || i.kind==Breach.defective) &&
      x.event.time.through i.event then
    hinge ((accept v a i.debt t x.event).getD .unknown) (confirm i t x)
  else Evidence.no

def Made (v : Scope) (a : Register) (i : Incident) (t : Moment) (x : Row) :=
  i.event.through t=true ∧ (i.kind=.missing ∨ i.kind=.defective) ∧
  x.event.time.through i.event=true ∧ Act v a i.debt t x.event ∧ Proof i t x

theorem reason (v a i t x) : caused v a i t x=.yes ↔ Made v a i t x := by
  have k (o : Option Evidence) : o.getD .unknown=.yes ↔ o=some .yes := by
    cases o <;> simp
  simp only [caused,Made,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]
  cases u : i.event.through t <;> simp [u]
  split <;> simp_all [verified,k,stated,own,and_assoc]

def decide (v : Scope) (a : Register) (i : Incident) (t : Moment) (xs : List Row) :=
  let test := caused v a i t
  if !(EventKeys.distinct (xs.map (fun x => x.event.uid))) || xs.any (fun x => test x==.conflict)
     then Evidence.conflict
  else if xs.any (fun x => test x==.yes) then .yes
  else if xs.isEmpty || xs.any (fun x => test x==.unknown) then .unknown else .no

def Attributed (v : Scope) (a : Register) (i : Incident) (t : Moment) (xs : List Row) :=
  EventKeys.Unique (xs.map (fun x => x.event.uid)) ∧
  (∀ x∈xs, caused v a i t x≠.conflict) ∧ ∃ x∈xs,Made v a i t x

theorem because (v a i t xs) : decide v a i t xs=.yes ↔ Attributed v a i t xs := by
  have w (u z b m : Bool) :
      (if !u || z then Evidence.conflict else if b then .yes
        else if m then .unknown else .no)=.yes ↔ u=true ∧ ¬z=true ∧ b=true := by
    cases u <;> cases z <;> cases b <;> cases m <;> simp
  simp only [decide,w,EventKeys.distinct_iff,List.any_eq_true,beq_iff_eq,reason,Attributed]
  simp
end Dogma.Redress.Actors.Tasks.Cause
