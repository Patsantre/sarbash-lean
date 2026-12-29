import Dogma.FaultGround
import Dogma.EventKeys



set_option autoImplicit false
namespace Dogma.Redress.Fault.Conduct
inductive Element where | attention | step
  deriving Repr,DecidableEq
structure Need where
  key : Key
  detail : Element
  due : Moment
  deriving Repr,DecidableEq
inductive Source where
  | law (id : Key)
  | pact (id : Key) (debtor creditor : Person)
  | wish (who : Person)
  deriving Repr,DecidableEq

structure Extra where
  origin : Source
  debt : Bond
  context : Key
  starts : Moment
  ends : Option Moment
  inForce : Evidence
  more : List Need
  deriving Repr,DecidableEq

structure Setting where
  i : Incident
  context : Key
  usual : List Need
  extra : Option Extra
  deriving Repr,DecidableEq

def targets (b : Bond) : Source → Bool
  | .law _ => true
  | .pact _ d c => d==b.debtor && c==b.creditor
  | .wish _ => false

def BasisOf (b : Bond) (s : Source) :=
  (∃ n,s=.law n) ∨ ∃ n,s=.pact n b.debtor b.creditor

theorem source (b s) : targets b s=true ↔ BasisOf b s := by
  cases s <;> simp [targets,BasisOf]

def scope (z : Setting) (a : Extra) :=
  z.i.debt==a.debt && z.context==a.context && targets z.i.debt a.origin &&
    a.starts.through z.i.event && a.ends.all (z.i.event.earlier ·)

def AtIssue (z : Setting) (a : Extra) :=
  z.i.debt=a.debt ∧ z.context=a.context ∧ BasisOf z.i.debt a.origin ∧
    a.starts.through z.i.event=true ∧
    ∀ k,a.ends=some k → z.i.event.earlier k=true

theorem applicable (z a) : scope z a=true ↔ AtIssue z a := by
  cases e : a.ends <;> simp [scope,AtIssue,e,Option.all,source,and_assoc]

def suitable (z : Setting) :=
  z.i.debt.debtor != z.i.debt.creditor && decide (0<z.i.debt.units) &&
  (z.usual.any (fun d => d.detail==.attention)) &&
  (z.usual.any (fun d => d.detail==.step)) &&
  EventKeys.distinct (z.usual.map Need.key) &&
  z.usual.all (fun d => d.due.through z.i.event)

def valid (z : Setting) (a : Extra) :=
  !a.more.isEmpty && EventKeys.distinct ((z.usual++a.more).map Need.key) &&
    a.more.all (fun d => a.starts.through d.due && d.due.through z.i.event)

def extraSource (z : Setting) :=
  match z.extra with
  | none => Evidence.no
  | some a => if scope z a then (if valid z a then a.inForce else .conflict) else .no

def requires (z : Setting) (b : Bool) :=
  if b then z.usual++((z.extra.map Extra.more).getD []) else z.usual

def alternatives (z : Setting) :=
  if suitable z then (extraSource z).options.map (fun b => (b,requires z b)) else []

theorem choices (z b ds) :
    (b,ds)∈alternatives z ↔
    suitable z=true ∧ (extraSource z).allows b=true ∧ requires z b=ds := by
  cases e : suitable z <;> simp [alternatives,e,List.mem_map,Evidence.option_iff]
  exact ⟨fun ⟨_,q,rfl,p⟩ => ⟨q,p⟩,fun ⟨q,p⟩ => ⟨b,q,rfl,p⟩⟩

theorem elevated (z ds) : (true,ds)∈alternatives z ↔
    suitable z=true ∧ ∃ a,z.extra=some a ∧ AtIssue z a ∧ valid z a=true ∧
      a.inForce.allows true=true ∧ z.usual++a.more=ds := by
  rw [choices]
  cases h : z.extra with
  | none => simp [extraSource,h,Evidence.allows]
  | some a =>
    cases v : valid z a <;> cases s : scope z a <;>
      simp [extraSource,requires,h,v,s,←applicable,Evidence.allows]

theorem normal (z ds) (h : (false,ds)∈alternatives z) : z.usual=ds :=
  ((choices ..).mp h).2.2

theorem raised (z b ds) (h : (b,ds)∈alternatives z) (d)
    (k : d∈ds) (m : d ∉ z.usual) :
    b=true ∧ ∃ a,z.extra=some a ∧ BasisOf z.i.debt a.origin ∧
      a.inForce.allows true=true ∧ d∈a.more := by
  cases b with
  | false => rw [← normal _ _ h] at k;contradiction
  | true =>
    obtain ⟨_,a,j,q,_,w,rfl⟩ := (elevated ..).mp h
    exact ⟨rfl,a,j,q.2.2.1,w,((Joint.append ..).mp k).resolve_left m⟩

end Dogma.Redress.Fault.Conduct
