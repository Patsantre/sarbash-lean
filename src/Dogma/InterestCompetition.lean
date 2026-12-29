import Dogma.InterestWindow
import Dogma.OverlapReasons
import Dogma.EventKeys



set_option autoImplicit false
namespace Dogma.Overdue.Period.Competition
open Overlap (Fine Clause Rule Plea Why)
open Injury.Selection (Event Lock)
structure File where
  cause : Case
  kind : Redress.Breach
  cutoff : Moment
  history : List (Item Plea)
  exception : Option Clause
  sanction : Option Fine
  deriving Repr, DecidableEq

def incident (c : Case) (k : Redress.Breach) : Event :=
  ⟨c.book.reason.debt,c.fact.decision,c.start,k⟩

def File.event (a : File) := incident a.cause a.kind

def check (a : File) :=
  ready a.cause && a.event.suitable && a.cutoff.day==a.cause.throughDay &&
  EventKeys.disjoint a.cause.book.payments a.history &&
  a.history.all fun e => e.uid != a.cause.fact.decision && e.uid != a.cause.fact.evidence.uid

def value (f : Option Fine) (n : Option Nat) : Rule → Option (Nat × Nat)
  | .interest => n.map (fun i => (i,0))
  | .penalty => f.map (fun b => (0,b.amount))
  | .both => do let i ← n; let b ← f; return (i,b.amount)
  | .option | .openIssue => none

structure Row where
  rule : Rule
  reasons : List Why
  total : Option (Nat × Nat)
  deriving Repr, DecidableEq

def casesFor (a : File) (v : Lock) := Overlap.explain a.event v a.cutoff
  a.cause.asOf a.history a.exception a.sanction

def resolve (a : File) (v : Lock) (u : Nat → Evidence)
    (p : PublicationFile.Papers) (y : Nat) (w : Nat → Nat) :=
  if check a then
    (casesFor a v).map fun choices => choices.map fun z =>
      Row.mk z.1 z.2 (value a.sanction (bill .quotation a.cause u p y w) z.1)
  else none

theorem exactList (a v u p y w out) :
    resolve a v u p y w=some out ↔ check a=true ∧ ∃ xs, casesFor a v=some xs ∧
    xs.map (fun z => Row.mk z.1 z.2 (value a.sanction (bill .quotation a.cause u p y w) z.1))=out := by
  simp only [resolve,Defects.if_result,Option.map_eq_some']

theorem line (a v u p y w out r ks t) (h : resolve a v u p y w=some out) :
    Row.mk r ks t ∈ out ↔ ks=Overlap.grounds a.event v a.cutoff a.cause.asOf
      a.history a.exception a.sanction r ∧ ks≠[] ∧
      t=value a.sanction (bill .quotation a.cause u p y w) r := by
  obtain ⟨_,xs,m,rfl⟩ := (exactList ..).mp h
  constructor
  · intro k
    obtain ⟨⟨b,d⟩,e,z⟩ := List.mem_map.mp k
    cases z
    obtain ⟨f,g⟩ := (Overlap.exactEntry _ _ _ _ _ _ _ _ b d m).mp e
    exact ⟨f,g,rfl⟩
  rintro ⟨f,g,rfl⟩
  exact List.mem_map.mpr ⟨(r,ks),(Overlap.exactEntry _ _ _ _ _ _ _ _ r ks m).mpr ⟨f,g⟩,rfl⟩

theorem excludes (a v u p y w out ks t b) (h : resolve a v u p y w=some out)
    (f : a.sanction=some b) (hr : Row.mk .penalty ks t ∈ out) :
    t=some (0,b.amount) := by
  rw [((line _ _ _ _ _ _ _ _ _ _ h).mp hr).2.2,f]
  rfl

theorem concurrent (a v u p y w out ks i q) (h : resolve a v u p y w=some out)
    (hr : Row.mk .both ks (some (i,q)) ∈ out) :
    bill .quotation a.cause u p y w=some i ∧ ∃ b, a.sanction=some b ∧ b.amount=q := by
  have e := ((line _ _ _ _ _ _ _ _ _ _ h).mp hr).2.2
  cases j : bill .quotation a.cause u p y w <;> cases k : a.sanction <;>
    simp [value,j,k] at e ⊢
  exact ⟨e.1.symm,e.2.symm⟩
end Dogma.Overdue.Period.Competition
