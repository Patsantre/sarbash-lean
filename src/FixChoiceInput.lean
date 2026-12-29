import Safety



set_option autoImplicit false
namespace Revision.ProposalCheck
open Life Life.Ledger Mixed

structure Offer where
  source : EventId
  pool : Pool
  path : Path
  deriving Repr, DecidableEq

def paths (xs : List Offer) (j : EventId) (k : Pool) : List Path :=
  (xs.filter fun o => o.source == j && o.pool == k).map Offer.path



def select (xs : List Offer) : E.Plan := fun j k =>
  match paths xs j k with
  | [q] => some q
  | _ => none

def Unique (xs : List Offer) : Prop := ∀ j k, (paths xs j k).length ≤ 1

structure Request where
  story : Model.Input
  facts : E.Facts := ⟨fun _ => none, fun _ _ => none⟩
  awareness : EventId → Option (E.Dated Awareness) := fun _ => none
  offsets : Notice.File := {}
  offers : List Offer := []

def Request.input (s : Request) : Input :=
  ⟨s.story, ⟨s.facts, s.awareness, select s.offers⟩, s.offsets⟩

variable {xs : List Offer} {j : EventId} {k : Pool} {q : Path} {o : Offer}

theorem mem_paths : q ∈ paths xs j k ↔ Offer.mk j k q ∈ xs := by
  constructor
  · intro h
    obtain ⟨⟨u,v,w⟩,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨m,key⟩ := List.mem_filter.mp mem
    simp only [Bool.and_eq_true,beq_iff_eq] at key
    obtain ⟨rfl,rfl⟩ := key
    exact m
  · intro h
    exact List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨h,by simp⟩,rfl⟩

theorem selected : select xs j k = some q ↔ paths xs j k = [q] := by
  unfold select
  cases paths xs j k with
  | nil => simp
  | cons _ tail => cases tail <;> simp

theorem origin (h : select xs j k = some q) : Offer.mk j k q ∈ xs := by
  apply mem_paths.mp
  rw [selected.mp h]
  exact List.mem_cons_self ..

theorem Unique.reflect (u : Unique xs) (m : o ∈ xs) :
    paths xs o.source o.pool = [o.path] := by
  have h : o.path ∈ paths xs o.source o.pool := mem_paths.mpr m
  have lim := u o.source o.pool
  cases e : paths xs o.source o.pool with
  | nil => simp_all
  | cons q qs =>
    cases qs <;> simp_all

theorem Unique.exactly (u : Unique xs) :
    select xs j k = some q ↔ Offer.mk j k q ∈ xs :=
  ⟨origin, fun m => selected.mpr (u.reflect m)⟩


theorem unique_iff : Unique xs ↔ ∀ o ∈ xs, select xs o.source o.pool = some o.path := by
  constructor
  · exact fun u o m => selected.mpr (u.reflect m)
  · intro h j k
    cases e : paths xs j k with
    | nil => decide
    | cons p ps =>
      have m : p ∈ paths xs j k := e.symm ▸ List.mem_cons_self ..
      have eq : paths xs j k = [p] := selected.mp (h _ (mem_paths.mp m))
      rw [e] at eq
      rw [eq]; exact Nat.le_refl _


def Encodes (i : Input) (xs : List Offer) : Prop :=
  ∀ j k, paths xs j k = (i.evidence.select j k).toList

def restore (i : Input) (xs : List Offer) (_ : Encodes i xs) : Request :=
  ⟨i.story, i.evidence.facts, i.evidence.awareness, i.offsets, xs⟩

theorem restored {i : Input} (h : Encodes i xs) :
    (restore i xs h).input = i ∧ Unique xs := by
  have eq : select xs = i.evidence.select := by
    funext j k
    unfold select
    rw [h]
    cases i.evidence.select j k <;> rfl
  constructor
  · unfold Request.input restore
    dsimp only
    rw [eq]
  · intro j k
    rw [h]
    cases i.evidence.select j k <;> simp [Option.toList]

theorem encodes_input (s : Request) : Encodes s.input s.offers ↔ Unique s.offers := by
  constructor
  · exact fun h => (restored h).2
  · intro u j k
    change paths s.offers j k = (select s.offers j k).toList
    unfold select
    have le := u j k
    cases e : paths s.offers j k with
    | nil => rfl
    | cons _ qs =>
      rw [e] at le
      cases qs <;> first | rfl | simp at le

end Revision.ProposalCheck
