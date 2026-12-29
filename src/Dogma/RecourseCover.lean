import Dogma.RecourseBirth




set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Personal.Transfer.RecourseBirth
open Collateral Backing Obligations.Security

inductive Timing where
  | existing
  | prospective
  deriving DecidableEq

structure Entry where
  relation : Relation
  origin : Source
  since : Moment
  ceased : Option Moment
  deriving DecidableEq




def supports (r : Timing) (start t : Moment) (q : Bond) (x : Entry) :=
  let a := x.relation
  a.main==q && attaches a && authorized x.origin a.method &&
  (r==.prospective || start.through x.since) &&
  x.since.through t && x.ceased.all (fun e => t.earlier e)

def Instrument (r : Timing) (start t : Moment) (q : Bond) (x : Entry) :=
  let a := x.relation
  a.main=q ∧ Tied a ∧
  (a.method ∈ methods ∨
    (∃ n, a.method=.other .law n ∧ x.origin.recognized=true) ∨
    (∃ n, a.method=.other .agreement n ∧ x.origin.pact=true ∧
        x.origin.signedByGiver=true ∧ x.origin.noConflict=true)) ∧
  (r=.prospective ∨ start.through x.since=true) ∧
  x.since.through t=true ∧ ∀ d, x.ceased=some d → t.earlier d=true

theorem supports_iff (r start t q x) :
    supports r start t q x=true ↔ Instrument r start t q x := by
  have f (xs : Option Moment) : xs.all (fun d => t.earlier d)=true ↔
      ∀ d, xs=some d → t.earlier d=true := by cases xs <;> simp [Option.all]
  simp only [supports,Instrument,Bool.and_eq_true,beq_iff_eq,attaches_iff,Backing.source,
    Bool.or_eq_true,f,and_assoc]

structure Book where
  rows : List Entry
  complete : Bool

inductive Finding where
  | secured
  | bare
  | unresolved
  deriving DecidableEq, Repr

def report (r : Timing) (b : Case) (k : Key) (a : Book) :=
  (inquire b k).map fun q =>
    let xs := a.rows.filter (supports r b.payment.paid.delivery.time b.cut q)
    (q,xs, if xs.isEmpty then (if a.complete then Finding.bare else .unresolved)
      else .secured)

def read (r b k a) := (report r b k a).map fun p => p.2.2

def Listed (r : Timing) (b : Case) (q : Bond) (a : Book) :=
  ∃ x ∈ a.rows, Instrument r b.payment.paid.delivery.time b.cut q x

theorem member {r b k a q xs j} (h : report r b k a=some (q,xs,j)) (x : Entry) :
    x ∈ xs ↔ x ∈ a.rows ∧ Instrument r b.payment.paid.delivery.time b.cut q x := by
  rw [report,Option.map_eq_some'] at h
  obtain ⟨_,_,e⟩ := h
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl,_⟩ := e
  simp [List.mem_filter,supports_iff]

theorem outcomes (r : Timing) (b : Case) (k : Key) (a : Book) (j : Finding) :
    read r b k a=some j ↔
    Settled b k ∧
      ((j=.secured ∧ Listed r b (owed b.payment k) a) ∨
       (¬Listed r b (owed b.payment k) a ∧
        (j=.bare ∧ a.complete=true ∨ j=.unresolved ∧ a.complete=false))) := by
  let q := owed b.payment k
  let xs := a.rows.filter (supports r b.payment.paid.delivery.time b.cut q)
  have m : Listed r b q a ↔ ∃ x, x ∈ xs := by
    simp only [Listed,xs,List.mem_filter,supports_iff]
  have e : xs.isEmpty=true ↔ ¬Listed r b q a := by
    rw [m]
    cases xs with
    | nil => simp [List.isEmpty]
    | cons x l => exact iff_of_false (by simp [List.isEmpty]) (fun z => z ⟨x,.head _⟩)
  cases c : inquire b k with
  | none =>
    have no : ¬Settled b k := fun h => by
      have v := (inquire_iff b k q).mpr ⟨h,rfl⟩
      rw [c] at v
      contradiction
    simp [read,report,c,no]
  | some z =>
    obtain ⟨ok,rfl⟩ := (inquire_iff ..).mp c
    change inquire b k=some q at c
    have v : read r b k a=some (if xs.isEmpty then
        (if a.complete then Finding.bare else .unresolved) else .secured) := by
      rw [read,report,c]; rfl
    rw [v]
    by_cases u : Listed r b q a <;> cases h : a.complete <;> cases j <;>
      simp [ok,←show q=owed b.payment k from rfl,e,u,h]

theorem bare_iff (r b k a) :
    read r b k a=some .bare ↔ Settled b k ∧ a.complete=true ∧
      ∀ x ∈ a.rows, ¬ Instrument r b.payment.paid.delivery.time b.cut (owed b.payment k) x := by
  rw [outcomes]
  simp [Listed,and_comm]

theorem distinctDebt {b k q} (ok : inquire b k=some q)
    {r start t} {x : Entry} (old : x.relation.main.key=b.payment.primary.b.key) :
    ¬Instrument r start t q x := by
  intro yes
  exact (originOf ok).2.1 ((congrArg Bond.key yes.1).symm.trans old)

theorem nothingInherited {b k q} (ok : inquire b k=some q)
    (r : Timing) (a : Book) (old : ∀ x ∈ a.rows, x.relation.main.key=b.payment.primary.b.key) :
    read r b k a=some (if a.complete then .bare else .unresolved) := by
  have no : ¬ Listed r b q a := by
    rintro ⟨x,m,p⟩
    exact distinctDebt ok (old x m) p
  obtain ⟨s,rfl⟩ := (inquire_iff ..).mp ok
  rw [outcomes]
  cases g : a.complete <;> simp [s,no,g]

end Dogma.Personal.Transfer.RecourseBirth
