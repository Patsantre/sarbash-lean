import Dogma.CeilingReview
import Dogma.FaultConsistent
import Dogma.FaultTrials
import Dogma.DamagesJoint


set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Dogma.Redress.Cap


private def subtotal (u : Fault.View) (v : Fault.Strength) (a : Fault.File) (t : Moment)
    (l : Loss) (r : Reach) (e : Entry) (s : Option Law) (c : Clause) :=
  if a.breach == e.incident && l.units == full e then
    (Fault.award u v a t l).map (fun _ => due r e s c t)
  else none

private theorem subtotal_iff (u v a t l r e s c n) :
    subtotal u v a t l r e s c = some n ↔
      a.breach = e.incident ∧ l.units = full e ∧ Fault.liable (Fault.resolve u v a t) = .yes ∧
      Interest a.breach t l ∧ l.id ≠ a.breach.debt.key ∧ due r e s c t = n := by
  have h : (Fault.award u v a t l).map (fun _ => due r e s c t) = some n ↔
      (∃ b, Fault.award u v a t l = some b) ∧ due r e s c t = n := by
    cases Fault.award u v a t l <;> simp
  unfold subtotal
  split
  · next ok =>
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    simp [h,Fault.attach,ok.1,ok.2,and_assoc]
  · next fail =>
    simp only [Bool.and_eq_true,beq_iff_eq] at fail
    simp
    exact fun x y => False.elim (fail ⟨x,y⟩)



structure Docket where
  id : Key
  currency : Key
  date : Moment
  deriving DecidableEq, Repr

def issue (d : Docket) (e : Entry) : Injury.Selection.Event :=
  ⟨e.incident.debt,d.id,e.incident.event,e.incident.kind⟩

def payable (u : Fault.View) (v : Fault.Strength) (a : Fault.File) (t : Moment)
    (l : Loss) (r : Reach) (e : Entry) (s : Option Law) (c : Clause) (d : Docket) :=
  if Injury.Selection.live (issue d e) && (issue d e).suitable &&
    l.id == d.id && l.currency == d.currency && l.atTime == d.date then
      subtotal u v a t l r e s c
  else none

theorem payable_iff (u v a t l r e s c d n) :
    payable u v a t l r e s c d = some n ↔
      a.breach = e.incident ∧ l.units = full e ∧ Fault.liable (Fault.resolve u v a t) = .yes ∧
      Interest a.breach t l ∧ l.id ≠ a.breach.debt.key ∧ due r e s c t = n ∧
      e.incident.debt.debtor ≠ e.incident.debt.creditor ∧ 0 < e.incident.debt.units ∧
      ((e.incident.debt.conduct=.doAct ∧ (e.incident.kind=.missing ∨ e.incident.kind=.defective)) ∨
       (e.incident.debt.conduct=.abstain ∧ e.incident.kind=.forbidden)) ∧
      l.id=d.id ∧ l.currency=d.currency ∧ l.atTime=d.date := by
  have check (ok : Bool) (val : Option Nat) :
      (if ok then val else none) = some n ↔ ok = true ∧ val = some n := by
    cases ok <;> simp
  unfold payable
  rw [check]
  simp only [Bool.and_eq_true,Injury.Selection.live,
    Injury.Selection.suitable_iff,bne_iff_ne,beq_iff_eq,decide_eq_true_eq,issue,subtotal_iff]
  simp [and_assoc,and_left_comm,and_comm]

theorem eventRequired {u v a t l r e s c d n}
    (h : payable u v a t l r e s c d = some n) :
    e.incident.event.through t = true ∧ e.incident.kind ≠ .none ∧ a.wrongful.fact = .yes ∧
    a.wrongful.atTime.through (Fault.record a.close t) = true := by
  obtain ⟨same,_,basis,_⟩ := (payable_iff ..).mp h
  obtain ⟨reg,k,_,p,q⟩ := Fault.positiveRecord u v a t basis
  rw [← same]
  exact ⟨reg.1,k,p,q⟩

namespace Trials
def breachAt (ev : Evidence) : Fault.File :=
  {Fault.Trials.file true Fault.Trials.no Fault.Trials.no 6 with
    breach := entry.incident, wrongful := ⟨⟨4,2⟩,ev⟩}
def injury := {Fault.Trials.harm with atTime := ⟨4,2⟩, units := 100}
def record : Docket := ⟨8,1,⟨4,2⟩⟩
def capped (r : Reach) (d : Moment) (a := breachAt .yes) (l := injury) (e := entry) :=
  payable .business .text a d l r e restriction b record

theorem joined :
    sheet .author entry restriction b ⟨4,1⟩ = [3,100,80,1] ∧
    capped .author ⟨4,1⟩ = none ∧
    capped .author t = some 80 ∧ capped .common t = some 30 ∧
    capped .author t (breachAt .no) = none ∧
    capped .author t (breachAt .unknown) = none ∧
    capped .author t (breachAt .yes) {injury with units := 90} = none ∧
    capped .author t (breachAt .yes) {injury with victim := 5} = none ∧
    capped .author t {breachAt .yes with breach := {entry.incident with kind := .none}}
      injury {entry with incident := {entry.incident with kind := .none}} = none ∧
    payable .business .text (breachAt .yes) t injury .common entry restriction
      {b with cap:=0} record = some 0 := by
  repeat' first | apply And.intro | rfl
def reassess (debt : Bond) (k : Breach) :=
  let i := {entry.incident with debt:=debt,kind:=k}
  capped .author t {breachAt .yes with breach:=i}
    {injury with victim:=debt.creditor} {entry with incident:=i}

theorem identifiers :
    capped .author t (breachAt .yes) {injury with id:=99}=none ∧
    capped .author t (breachAt .yes) {injury with currency:=2}=none ∧
    capped .author t (breachAt .yes) {injury with atTime:=⟨5,0⟩}=none ∧
    reassess Cases.part .forbidden=none ∧
    reassess {Cases.part with units:=0} .missing=none ∧
    reassess {Cases.part with creditor:=2} .missing=none ∧
    reassess {Cases.part with conduct:=.abstain} .forbidden=some 80 ∧
    reassess Cases.part .missing=some 80 ∧
    payable .business .text (breachAt .yes) t injury .author entry restriction
      {b with signed:=⟨4,3⟩} record = some 30 := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Redress.Cap
