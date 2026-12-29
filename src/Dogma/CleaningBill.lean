import Dogma.CleaningYear
import Dogma.Defects



set_option autoImplicit false
namespace Dogma.Redress.Nature.Clean
open Trials (reading)
def start := Moment.mk 8 4

def cash (xs : Journal) (t : Moment) : List (Item Delivery) :=
  (seen xs t).filterMap fun e => match e.what with
  | .bank d => some ⟨e.uid,e.deal,e.time,d⟩
  | _ => none

def cleanStep (j : Judgment) (xs : Journal) (t : Moment) (e : Item Step) :=
  e.uid != j.number && start.earlier e.time &&
  match e.what with
  | .visit w => decide (w.shift<12)
  | .bank d =>
    let b := penaltyObligation reading .principles j e.time.day
    decide (j.start<e.time.day) && b.direct ⟨e.uid,e.deal,e.time,d⟩ &&
       decide (volume b e.time (cash xs t)≤b.units)

def accepted (j : Judgment) (xs : Journal) (t : Moment) :=
  start.through t && Trace.ordered (seen xs t) &&
  (seen xs t).all (cleanStep j xs t)

structure Report where
  assessed : Nat
  debt : Nat
  notDone : List Nat
  late : List Nat
  deriving DecidableEq, Repr

def missed (xs : Journal) (t : Moment) :=
  (pending xs t).filter fun i => (due i).through t

def issued (alt : Bool) (xs : Journal) (t : Moment) (n : Nat) :=
  Choice.candidate (request alt xs t) n

def review (alt : Bool) (xs : Journal) (t : Moment) (n : Nat) : Option Report :=
  let j := issued alt xs t n
  if permits alt xs t n && accepted j xs t then
    (collect reading .principles j t (cash xs t)).map
      fun k => ⟨charge reading .principles j t.day,k,pending xs t,missed xs t⟩
  else none

theorem checked (a xs t n r) : review a xs t n=some r ↔
    let j := issued a xs t n
    a=false ∧ Choice.Permitted reading .principles (request a xs t) n ∧
    start.through t=true ∧ Trace.ordered (seen xs t)=true ∧
    (∀ e∈xs,e.time.through t=true → cleanStep j xs t e=true) ∧
    collect reading .principles j t (cash xs t)=some r.debt ∧
    r.assessed=charge reading .principles j t.day ∧
    r.notDone=pending xs t ∧ r.late=missed xs t := by
  cases r
  unfold review
  dsimp only
  rw [Defects.if_result]
  cases collect reading .principles (issued a xs t n) t (cash xs t) <;>
    simp [lawful,accepted,List.all_eq_true,seen,List.mem_filter,and_assoc]
  intro _ _ _ _ _
  exact ⟨fun ⟨g,i,l,m⟩ => ⟨i,g.symm,l.symm,m.symm⟩,fun ⟨i,g,l,m⟩ => ⟨g.symm,i,l.symm,m.symm⟩⟩

theorem dueNow (a xs t n r i) (h : review a xs t n=some r) :
    i∈r.late ↔ i<12 ∧ (due i).through t=true ∧
      ∀ e∈xs,e.time.through t=true → ¬Done i e := by
  obtain ⟨_,_,_,_,_,_,_,_,q⟩ := (checked ..).mp h
  rw [q]
  simp [missed,List.mem_filter,notCompleted,and_assoc,and_left_comm,and_comm]

theorem sameWork (a xs t n r b id d u p m w)
    (h : review a xs t n=some r)
    (k : review b (xs++[⟨id,d,u,.bank p⟩]) t m=some w) :
    r.notDone=w.notDone ∧ r.late=w.late := by
  obtain ⟨_,_,_,_,_,_,_,f,g⟩ := (checked ..).mp h
  obtain ⟨_,_,_,_,_,_,_,l,o⟩ := (checked ..).mp k
  simp [f,g,l,o,missed,unchanged]
end Dogma.Redress.Nature.Clean
