import Dogma.ConditionalClusterTerms

set_option autoImplicit false
namespace Dogma.Conditions.Relation.TermCluster

open Cluster (Layout Text Result localRows others)





structure Annex where
  drop : List Key
  alter : Option (Key × Nat)
  deriving Repr, DecidableEq

def plain : Annex := ⟨[], none⟩

def suitable (x : Layout) (a : Term) (p : Annex) :=
  let bs := others x a.deal
  (a.changed == .endRight || (a.changed == .endDeal && p == plain)) &&
  EventKeys.distinct p.drop &&
  p.drop.all (fun k => bs.any fun b => b.key == k) &&
  match p.alter with
  | none => true
  | some (k,n) => decide (k ∉ p.drop) && decide (0 < n) &&
      bs.any fun b => b.key == k && b.units != n


def InScope (x : Layout) (a : Term) (p : Annex) : Prop :=
  (a.changed = .endRight ∨ (a.changed = .endDeal ∧ p = plain)) ∧
  EventKeys.Unique p.drop ∧
  (∀ k ∈ p.drop, ∃ b ∈ x.opening, b.deal = a.deal ∧
    b.key ≠ x.target.key ∧ b.key = k) ∧
  (∀ k n, p.alter = some (k,n) → k ∉ p.drop ∧ 0 < n ∧
    ∃ b ∈ x.opening, b.deal = a.deal ∧ b.key ≠ x.target.key ∧ b.key = k ∧ b.units ≠ n)

theorem suitable_iff (x a p) : suitable x a p = true ↔ InScope x a p := by
  cases h : p.alter with
  | none => simp [suitable, InScope, h, EventKeys.distinct_iff, List.all_eq_true,
      List.any_eq_true, Cluster.other_iff, and_assoc]
  | some pair =>
    cases pair
    simp [suitable, InScope, h, EventKeys.distinct_iff, List.all_eq_true,
      List.any_eq_true, Cluster.other_iff, and_assoc]



structure File where
  complete : Evidence
  signatures : List ((Person × Text) × Annex)
  deriving Repr, DecidableEq

def File.forAnnex (d : File) (p : Annex) : Cluster.Record :=
  ⟨d.complete, (d.signatures.filter fun s => s.2 == p).map Prod.fst⟩

theorem signature_iff (d : File) (p s) :
    s ∈ (d.forAnnex p).signatures ↔ (s,p) ∈ d.signatures := by
  simp only [File.forAnnex, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨i,q⟩,⟨m,rfl⟩,rfl⟩
    exact m
  · exact fun m => ⟨(s,p),⟨m,rfl⟩,rfl⟩

def attach (d : Cluster.Record) (p : Annex) : File :=
  ⟨d.complete, d.signatures.map fun s => (s,p)⟩

def signed (x : Layout) (a : Term) (w : Watch) (p : Annex) :=
  attach (Cluster.signed x a w) p

theorem extract (d p) : (attach d p).forAnnex p = d := by
  cases d with
  | mk full ss =>
    suffices h : (((ss.map fun s => (s,p)).filter fun s => s.2 == p).map Prod.fst) = ss by
      exact congrArg (Cluster.Record.mk full) h
    induction ss with
    | nil => rfl
    | cons s ss ih => simp only [List.map_cons, List.filter_cons, beq_self_eq_true, if_true, ih]

def Consent (x : Layout) (a : Term) (w : Watch) (p : Annex) (d : File) :=
  d.complete = .yes ∧
  ((x.target.debtor, Cluster.document x a w),p) ∈ d.signatures ∧
  ((x.target.creditor, Cluster.document x a w),p) ∈ d.signatures

def Admissible (v : Source) (x : Layout) (a : Term) (w : Watch) (p : Annex) (d : File) :=
  InScope x a p ∧ Consent x a w p d ∧ Cluster.Ready v x a w

theorem consent_signed (x a w p) : Consent x a w p (signed x a w p) := by
  simp [Consent, signed, attach, Cluster.signed]



theorem fixedText (x a w p y t u q) (h : Consent x a w p (signed y t u q)) :
    Cluster.document x a w = Cluster.document y t u ∧ p = q := by
  have s := h.2.1
  simp only [signed, attach, Cluster.signed, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at s
  rcases s with ⟨⟨_,e⟩,f⟩ | ⟨⟨_,e⟩,f⟩ <;> exact ⟨e,f⟩

def revise (p : Annex) (b : Bond) : Bond :=
  match p.alter with
  | none => b
  | some (k,n) => if b.key = k then {b with units := n} else b

def remaining (p : Annex) (bs : List Bond) :=
  (bs.filter fun b => decide (b.key ∉ p.drop)).map (revise p)

def finish (p : Annex) (r : Result) :=
  if r.cause.isSome then {r with rest := remaining p r.rest} else r



def run (v : Source) (x : Layout) (a : Term) (w : Watch) (p : Annex) (d : File) :=
  if suitable x a p then
    (Cluster.confirm v x a w (d.forAnnex p)).map (finish p)
  else none

theorem plain_id (r) : finish plain r = r := by
  have e (bs) : remaining plain bs = bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih => exact congrArg (List.cons b) ih
  unfold finish
  split <;> simp [e]


theorem original (v x a w d) (endOnly : a.changed = .endRight ∨ a.changed = .endDeal) :
    run v x a w plain (attach d plain) = Cluster.confirm v x a w d := by
  have ok : suitable x a plain = true := by
    rcases endOnly with h | h <;> simp [suitable, h, plain, EventKeys.distinct]
  rw [run, if_pos ok, extract]
  cases Cluster.confirm v x a w d <;> simp [plain_id]

end Dogma.Conditions.Relation.TermCluster
