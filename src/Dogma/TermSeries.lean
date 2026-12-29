import Dogma.TermClusterLaw




set_option autoImplicit false
namespace Dogma.Conditions.Relation.TermSeries
open Cluster (Layout Text Result localRows others)

abbrev Table := List (Key × Nat)

def suitable (x : Layout) (a : Term) (p : Table) :=
  a.changed==Change.alter && EventKeys.distinct (p.map Prod.fst) &&
    p.all fun y => decide (0<y.2) &&
      (others x a.deal).any fun b => b.key==y.1 && b.units != y.2

def InScope (x : Layout) (a : Term) (p : Table) :=
  a.changed=.alter ∧ EventKeys.Unique (p.map Prod.fst) ∧
  ∀ y∈p, 0<y.2 ∧ ∃ b∈x.opening, b.deal=a.deal ∧ b.key≠x.target.key ∧
    b.key=y.1 ∧ b.units≠y.2

theorem suitable_iff (x a p) : suitable x a p=true ↔ InScope x a p := by
  simp [suitable,InScope,EventKeys.distinct_iff,List.all_eq_true,List.any_eq_true,
    Cluster.other_iff,and_assoc]

structure File where
  complete : Evidence
  signatures : List ((Person × Text) × Table)
  deriving Repr, DecidableEq

def File.forTable (d : File) (p : Table) : Cluster.Record :=
  ⟨d.complete, (d.signatures.filter fun s => s.2 == p).map Prod.fst⟩

theorem signature_iff (d : File) (p s) :
    s ∈ (d.forTable p).signatures ↔ (s,p) ∈ d.signatures := by
  simp only [File.forTable, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨i,q⟩,⟨m,rfl⟩,rfl⟩
    exact m
  · exact fun m => ⟨(s,p),⟨m,rfl⟩,rfl⟩

def attach (d : Cluster.Record) (p : Table) : File :=
  ⟨d.complete, d.signatures.map fun s => (s,p)⟩

def signed (x : Layout) (a : Term) (w : Watch) (p : Table) :=
  attach (Cluster.signed x a w) p

theorem extract (d p) : (attach d p).forTable p = d := by
  cases d with
  | mk full ss =>
    suffices h : (((ss.map fun s => (s,p)).filter fun s => s.2 == p).map Prod.fst) = ss by
      exact congrArg (Cluster.Record.mk full) h
    induction ss with
    | nil => rfl
    | cons s ss ih => simp only [List.map_cons, List.filter_cons, beq_self_eq_true, if_true, ih]

def Consent (x : Layout) (a : Term) (w : Watch) (p : Table) (d : File) :=
  d.complete = .yes ∧
  ((x.target.debtor, Cluster.document x a w),p) ∈ d.signatures ∧
  ((x.target.creditor, Cluster.document x a w),p) ∈ d.signatures

def Admissible (v : Source) (x : Layout) (a : Term) (w : Watch) (p : Table) (d : File) :=
  InScope x a p ∧ Consent x a w p d ∧ Cluster.Ready v x a w

theorem consent_signed (x a w p) : Consent x a w p (signed x a w p) := by
  simp [Consent, signed, attach, Cluster.signed]



theorem fixedText (x a w p y t u q) (h : Consent x a w p (signed y t u q)) :
    Cluster.document x a w = Cluster.document y t u ∧ p = q := by
  have s := h.2.1
  simp only [signed, attach, Cluster.signed, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at s
  rcases s with ⟨⟨_,e⟩,f⟩ | ⟨⟨_,e⟩,f⟩ <;> exact ⟨e,f⟩


def amount : Table → Key → Option Nat
  | [],_ => none
  | (k,n)::rest,who => if k=who then some n else amount rest who

theorem amount_iff (p : Table) (b : EventKeys.Unique (p.map Prod.fst)) (k n) :
    amount p k=some n ↔ (k,n)∈p := by
  induction p with
  | nil => simp [amount]
  | cons h ps ih =>
    obtain ⟨x,y⟩ := h
    rw [List.map_cons] at b
    cases b with
    | add fresh tail =>
      by_cases e : x=k
      · subst x
        have no : (k,n)∉ps := fun q => fresh (List.mem_map.mpr ⟨_,q,rfl⟩)
        simp [amount,no,eq_comm]
      · simp [amount,e,Ne.symm e,ih tail]

def revise (p : Table) (b : Bond) : Bond :=
  {b with units:=(amount p b.key).getD b.units}

theorem selected (p) (b : Bond) (n) (u : EventKeys.Unique (p.map Prod.fst)) (m : (b.key,n)∈p) :
    revise p b={b with units:=n} := by
  simp [revise,(amount_iff _ u _ _).mpr m]

theorem untouched (p : Table) (b : Bond) (h : b.key∉p.map Prod.fst) :
    revise p b=b := by
  have e : amount p b.key=none := by
    induction p with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨k,n⟩ := x
      simp only [List.map_cons,List.mem_cons,not_or] at h
      simp [amount,Ne.symm h.1,ih h.2]
  simp [revise,e]

def finish (p : Table) (r : Result) :=
  if r.cause.isSome then {r with rest:=r.rest.map (revise p)} else r

def run (v : Source) (x : Layout) (a : Term) (w : Watch) (p : Table) (d : File) :=
  if suitable x a p then (Cluster.confirm v x a w (d.forTable p)).map (finish p)
  else none

end Dogma.Conditions.Relation.TermSeries
