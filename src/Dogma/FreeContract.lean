import Dogma.SpecificAuthority
import Dogma.FaithSources




set_option autoImplicit false
namespace Dogma.Origin.Freedom
open Specific

inductive Service where | report | checkRisk
  deriving Repr, DecidableEq
inductive Price where | pay | contribute
  deriving Repr, DecidableEq
structure Form where
  task : Service
  back : Price
  deriving Repr, DecidableEq

structure Clause where
  form : Form
  count : Nat
  mayVary : Bool
  deriving Repr, DecidableEq

structure Draft where
  version : Nat
  deal : Deal
  id : Key
  main : Key
  other : Key
  form : Form
  topic : Nat
  units : Nat
  value : Nat
  code : Nat
  deriving Repr, DecidableEq

def duty (m : Assembly) (d : Draft) : Bond :=
  ⟨d.main,d.deal,d.id,.agreement,m.first,m.second,.doAct,
    match d.form.task with
    | .report => .information d.topic
    | .checkRisk => .check d.topic,
    d.units⟩
def exchange (m : Assembly) (d : Draft) : Bond :=
  ⟨d.other,d.deal,d.id,.agreement,m.second,m.first,.doAct,
    match d.form.back with
    | .pay => .money d.code
    | .contribute => .contribution d.code,
    d.value⟩

structure File where
  meeting : Assembly
  papers : List Draft
  clauses : List Clause
  complete : Bool
  permitted : Option Bool
  deriving Repr, DecidableEq

def papers (f : File) := f.papers.filter (fun d => d.version == f.meeting.draft)
def lookup (f : File) (d : Draft) := f.clauses.filter (fun c => c.form == d.form)
def sound (f : File) (d : Draft) :=
  concord f.meeting && f.permitted == some true && d.main != d.other &&
    decide (0 < d.units) && decide (0 < d.value)
def Valid (f : File) (d : Draft) :=
  Agreed f.meeting ∧ f.permitted=some true ∧ d.main ≠ d.other ∧ 0<d.units ∧ 0<d.value

theorem sound_iff (f d) : sound f d=true ↔ Valid f d := by
  simp [sound,Valid,concord_iff,and_assoc]

inductive Choice where
  | novel | standard | different (usual : Nat)
  deriving Repr, DecidableEq

def kind (f : File) (d : Draft) : Option Choice :=
  match lookup f d with
  | [] => if f.complete then some .novel else none
  | [c] => if c.count == 0 then none else if d.units == c.count then some .standard
    else if c.mayVary then some (.different c.count) else none
  | _ => none

def Known (f : File) (d : Draft) : Choice → Prop
  | .novel => lookup f d=[] ∧ f.complete=true
  | .standard => ∃ c, lookup f d=[c] ∧ c.count ≠ 0 ∧ d.units=c.count
  | .different n => ∃ c, lookup f d=[c] ∧ c.count ≠ 0 ∧ d.units≠c.count ∧
      c.mayVary=true ∧ c.count=n

theorem kind_iff (f d k) : kind f d = some k ↔ Known f d k := by
  cases h : lookup f d with
  | nil => cases k <;> cases a : f.complete <;> simp [kind,Known,h,a]
  | cons c cs =>
    cases cs with
    | cons x xs => cases k <;> simp [kind,Known,h]
    | nil =>
      cases k <;> by_cases z : c.count=0 <;> by_cases w : d.units=c.count <;>
        cases y : c.mayVary <;> simp [kind,Known,h,z,w,y] <;> simp_all

def decideText (f : File) : Option (Draft × Choice) :=
  match papers f with
  | [d] => if sound f d then (kind f d).map fun k => (d,k) else none
  | _ => none

theorem decide_iff (f d k) : decideText f=some (d,k) ↔
    papers f=[d] ∧ Valid f d ∧ Known f d k := by
  cases h : papers f with
  | nil => simp [decideText,h]
  | cons c cs =>
    cases cs with
    | cons v vs => simp [decideText,h]
    | nil =>
      by_cases t : c=d
      · subst c
        cases s : sound f d <;> cases g : kind f d <;>
          simp [decideText,h,←sound_iff,←kind_iff,s,g]
      cases s : sound f c <;> cases g : kind f c <;> simp [decideText,h,s,g,t]

def proposal (m : Assembly) (v : Assembly → Draft → Bond) (d : Draft) : Proposal :=
  ⟨d.version,none,.create (v m d)⟩
def creates (f : File) (v : Assembly → Draft → Bond) (d : Draft) :=
  meeting f.meeting (f.papers.map (proposal f.meeting v)) none (.create (v f.meeting d)) =
    some (.established (v f.meeting d))

theorem selected (f v) :
    ((f.papers.map (proposal f.meeting v)).filter (fun a => a.version==f.meeting.draft)) =
      (papers f).map (proposal f.meeting v) := by
  unfold papers
  induction f.papers with
  | nil => rfl
  | cons d ds ih =>
    cases h : d.version==f.meeting.draft <;> simp [proposal,List.filter,h] at ih ⊢ <;> exact ih

theorem effects (f d k) (h : decideText f=some (d,k)) :
    creates f duty d ∧ creates f exchange d ∧
    Faith.duty ⟨d.deal,f.meeting.first,f.meeting.second,.obligation⟩ Faith.writer
      .forming f.meeting.first f.meeting.second .regard=true := by
  obtain ⟨p,⟨g,_,_,a,b⟩,_⟩ := (decide_iff ..).mp h
  have m : d ∈ papers f := by simp [p]
  have e : d.version = f.meeting.draft := (beq_iff_eq _ _).mp (List.mem_filter.mp m).2
  have diff := g.1
  have u : f.meeting.first ∈ f.meeting.people := by simp [Assembly.people]
  have w : f.meeting.second ∈ f.meeting.people := by simp [Assembly.people]
  refine ⟨(meeting_iff ..).mpr ?_,(meeting_iff ..).mpr ?_,?_⟩
  · rw [selected,p]
    exact ⟨by simp [proposal,e],⟨⟨diff,g,u,w⟩,rfl⟩,a,rfl⟩
  · rw [selected,p]
    exact ⟨by simp [proposal,e],⟨⟨Ne.symm diff,g,w,u⟩,rfl⟩,b,rfl⟩
  · simp [Faith.duty_iff,Faith.Counterparts,diff,Faith.writer,Faith.Covered]
end Dogma.Origin.Freedom
