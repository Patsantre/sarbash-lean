import Dogma.FaultGround
import Dogma.ForceEvidence


set_option autoImplicit false
namespace Dogma.Redress.Fault.Fire
inductive Source where
  | industrial | natural | war | supplier | shortage | funds | excluded (reason : Key)
  deriving Repr, DecidableEq

def candidate : Source → Bool
  | .industrial | .natural | .war => true
  | _ => false

structure CauseReport where
  incident : Key
  factor : Key
  stated : Moment
  connection : Evidence
  major : Evidence
  unexpected : Evidence
  extraordinary : Evidence
  unavoidable : Evidence
  impossible : Evidence
  control : Evidence
  deriving DecidableEq, Repr
structure Accident where
  id : Key
  warehouse : Key
  deal : Deal
  debt : Key
  started : Moment
  restored : Option Moment
  deriving DecidableEq, Repr
structure Factor where
  id : Key
  target : Key
  warehouse : Key
  happened : Moment
  origin : Source
  deriving DecidableEq, Repr
structure Link where
  source : Factor
  report : CauseReport
  deriving DecidableEq, Repr

inductive Status where
  | alone | hidden | excluded | broken | missing | negative | conflict | assess
  deriving DecidableEq, Repr

def relates (i : Incident) (f : Accident) (z : Link) :=
  f.deal==i.debt.deal && f.debt==i.debt.key && z.source.target==f.id &&
  z.source.warehouse==f.warehouse && z.report.incident==f.id && z.report.factor==z.source.id &&
  z.source.id != f.id && z.source.happened.through f.started && f.started.through i.event &&
  i.event.through z.report.stated && f.restored.all (f.started.through ·)

def Related (i : Incident) (f : Accident) (z : Link) :=
  f.deal=i.debt.deal ∧ f.debt=i.debt.key ∧ z.source.target=f.id ∧
  z.source.warehouse=f.warehouse ∧ z.report.incident=f.id ∧ z.report.factor=z.source.id ∧
  z.source.id≠f.id ∧ z.source.happened.through f.started=true ∧ f.started.through i.event=true ∧
  i.event.through z.report.stated=true ∧ ∀ u, f.restored=some u → f.started.through u=true

theorem related_iff (i f z) : relates i f z=true ↔ Related i f z := by
  cases h : f.restored <;> simp [relates,Related,Option.all,h,and_assoc]

def inputs (z : Link) :=
  if z.source.origin=.industrial then [z.report.connection,z.report.major,z.report.unexpected]
  else [z.report.connection]

def examine (i : Incident) (f : Accident) (k : Moment) (l : Option Link) :=
  match l with
  | none => Status.alone
  | some z =>
    if !z.report.stated.through k then .hidden
    else if !relates i f z then .broken
    else if !candidate z.source.origin then .excluded
    else if decide (Evidence.conflict ∈ inputs z) then .conflict
    else if decide (Evidence.no ∈ inputs z) then .negative
    else if decide (Evidence.unknown ∈ inputs z) then .missing
    else .assess

theorem grounds (i f k z) :
    examine i f k (some z)=.assess ↔ z.report.stated.through k=true ∧ Related i f z ∧
      candidate z.source.origin=true ∧ ∀ a ∈ inputs z, a=.yes := by
  have all (xs : List Evidence) :
      (∀ a ∈ xs, a=Evidence.yes) ↔
      Evidence.conflict ∉ xs ∧ Evidence.no ∉ xs ∧ Evidence.unknown ∉ xs := by
    constructor
    · intro p
      exact ⟨fun h => by have := p _ h;contradiction,fun h => by have := p _ h;contradiction,
        fun h => by have := p _ h;contradiction⟩
    · rintro ⟨a,b,c⟩ u h;cases u <;> first | rfl | contradiction
  simp [examine,all,←related_iff,and_assoc]
  repeat' first | split | simp_all

def event (f : Accident) (z : Link) : Event :=
  let d := z.report
  ⟨f.debt,f.deal,.external,f.started,f.restored,⟨d.stated,d.extraordinary⟩,
    ⟨d.stated,d.unavoidable⟩,⟨d.stated,d.impossible⟩,⟨d.stated,d.control⟩⟩

def update (a : File) (t : Moment) (f : Accident) (l : Option Link) : Option File :=
  match examine a.breach f (record a.close t) l,l with
  | .assess, some z => some {a with events:=event f z::a.events}
  | .broken,_ | .conflict,_ => none
  | _,_ => some a

def reading (v : Strength) (a : File) (t : Moment) (f : Accident) (l : Option Link) :=
  (examine a.breach f (record a.close t) l,
    (update a t f l).map (fun b => resolve .business v b t))

theorem heard (v a t f z r) :
    reading v a t f (some z)=(.assess,some r) ↔
    z.report.stated.through (record a.close t)=true ∧ Related a.breach f z ∧
    candidate z.source.origin=true ∧ (∀ e ∈ inputs z, e=.yes) ∧
    resolve .business v {a with events:=event f z::a.events} t=r := by
  have h : reading v a t f (some z)=(.assess,some r) ↔
      examine a.breach f (record a.close t) (some z)=.assess ∧
      resolve .business v {a with events:=event f z::a.events} t=r := by
    cases k : examine a.breach f (record a.close t) (some z) <;> simp [reading,update,k]
  rw [h,grounds];simp [and_assoc]

theorem excluded (v) (a : File) (t f z) (h : examine a.breach f (record a.close t) (some z)=.excluded) :
    reading v a t f (some z)=(.excluded,some (resolve .business v a t)) := by simp [reading,update,h]
end Dogma.Redress.Fault.Fire
