import Dogma.HolderCoincidenceClaim
set_option autoImplicit false
namespace Dogma.Plural.HolderCoincidence.Exact
open Active External
open Dogma.Cession.Policy.Insurance.Batch (Perm)



def rest (w : Wire) (xs : List Wire) := xs.filter fun x => x.uid != w.uid

def enumerate (xs : List Wire) : List Moment → List (List Wire)
  | [] => if xs.isEmpty then [[]] else []
  | m::ms => (xs.filter (fun w => w.time == m)).bind fun w =>
      (enumerate (rest w xs) ms).map fun tail => w::tail

def sequences (xs : List Wire) := enumerate xs (stamps xs)

def Fresh (xs : List Wire) := Many.Distinct (xs.map Item.uid)

private theorem omit {w xs} (f : Fresh (w::xs)) : rest w (w::xs) = xs := by
  have keep (ts : List Wire) (a : w.uid ∉ ts.map Item.uid) : rest w ts = ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.map_cons,List.mem_cons,not_or] at a
      have k : t.uid ≠ w.uid := Ne.symm a.1
      simpa [rest,k] using congrArg (List.cons t) (ih a.2)
  cases f with
  | cons a _ => simpa [rest] using keep xs a

private theorem extract {w xs} (f : Fresh xs) (m : w ∈ xs) :
    Perm xs (w::rest w xs) := by
  induction xs with
  | nil => cases m
  | cons x xs ih =>
    rcases List.mem_cons.mp m with rfl|m
    · rw [omit f]; exact .refl _
    cases f with
    | cons fresh tail =>
      have ne : x.uid ≠ w.uid := fun e => fresh (List.mem_map.mpr ⟨w,m,e.symm⟩)
      have eq : rest w (x::xs) = x::rest w xs := by simp [rest,ne]
      rw [eq]
      exact .trans (.cons x (ih tail m)) (.swap ..)

theorem fresh_perm {xs ys} (f : Fresh xs) (p : Perm xs ys) : Fresh ys :=
  (Many.distinct_iff ..).mp ((p.map Item.uid).distinct.mp ((Many.distinct_iff ..).mpr f))

private theorem tailFresh {w xs} (f : Fresh (w::xs)) : Fresh xs := by
  cases f with | cons _ h => exact h

theorem enumerate_iff (xs ms ys) (f : Fresh xs) :
    ys ∈ enumerate xs ms ↔ Perm xs ys ∧ stamps ys = ms := by
  induction ms generalizing xs ys with
  | nil =>
    cases ys with
    | nil =>
      cases xs with
      | nil => exact ⟨fun _ => ⟨.nil,rfl⟩,fun _ => .head _⟩
      | cons w ws =>
        constructor
        · intro m; cases m
        · intro h; cases (h.1.mem w).mp (.head _)
    | cons y ys =>
      constructor
      · cases xs <;> simp [enumerate,List.isEmpty]
      · intro h; cases h.2
  | cons m ms ih =>
    rw [enumerate,Joint.collect]
    constructor
    · rintro ⟨w,i,j⟩
      obtain ⟨t,a,rfl⟩ := List.mem_map.mp j
      obtain ⟨k,e⟩ := List.mem_filter.mp i
      have h := extract f k
      obtain ⟨p,b⟩ := (ih _ _ (tailFresh (fresh_perm f h))).mp a
      refine ⟨.trans h (.cons _ p),?_⟩
      change w.time :: stamps t = m::ms
      rw [eq_of_beq e,b]
    · rintro ⟨p,e⟩
      cases ys with
      | nil => cases e
      | cons w ws =>
        have j := (p.mem w).mpr (.head _)
        obtain ⟨a,g⟩ := List.cons.inj e
        refine ⟨w,List.mem_filter.mpr ⟨j,beq_iff_eq .. |>.mpr a⟩,List.mem_map.mpr ⟨ws,?_,rfl⟩⟩
        have h : Perm (rest w xs) (rest w (w::ws)) := p.filter _
        rw [omit (fresh_perm f p)] at h
        exact (ih _ _ (tailFresh (fresh_perm f (extract f j)))).mpr ⟨h,g⟩

theorem sequences_iff {xs ys} (f : Fresh xs) :
    ys ∈ sequences xs ↔ Within xs ys :=
  (enumerate_iff _ _ _ f).trans ⟨fun ⟨a,b⟩ => ⟨a,b.symm⟩,fun p => ⟨p.perm,p.same.symm⟩⟩

theorem witness {xs} (f : Fresh xs) : xs ∈ sequences xs :=
  (sequences_iff f).mpr (original _)

end Dogma.Plural.HolderCoincidence.Exact
