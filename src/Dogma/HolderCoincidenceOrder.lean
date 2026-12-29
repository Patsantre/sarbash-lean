import Dogma.PluralPayout
import Dogma.InsuranceBatchFacts




set_option autoImplicit false
namespace Dogma.Plural.HolderCoincidence
open Active External
open Dogma.Cession.Policy.Insurance.Batch (Perm Ordered)

def stamps (ws : List Wire) := ws.map Item.time

structure Within (xs ys : List Wire) : Prop where
  perm : Perm xs ys
  same : stamps xs = stamps ys

theorem original (xs) : Within xs xs := ⟨.refl _, rfl⟩

theorem exchange (x y : Wire) (tail) (h : x.time = y.time) :
    Within (x::y::tail) (y::x::tail) :=
  ⟨.swap .., by simp [stamps,h]⟩

theorem sameValue {xs ys} (h : Perm xs ys) (f : Portion.Pick) :
    value f xs = value f ys := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [value,value,ih]
  | swap => simp only [value,Nat.add_left_comm]
  | trans _ _ a b => exact a.trans b

def allIn : Portion.Pick := fun _ => true

theorem noExcess {xs : List Wire} {n : Nat} (le : value allIn xs ≤ n)
    (f : Portion.Pick) : Portion.amount f allIn n xs = value f xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    change x.what.units + value allIn xs ≤ n at le
    rw [Portion.amount,value]
    have e : Portion.units allIn x = x.what.units := rfl
    simp only [e,Nat.min_eq_right (show x.what.units ≤ n by omega)]
    rw [ih (by omega)]

theorem suborder {xs : List Wire} (h : Ordered (stamps xs)) (f : Portion.Pick) :
    Ordered (stamps (xs.filter f)) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    cases h with
    | cons before tail =>
      rw [List.filter_cons]
      split
      · refine .cons ?_ (ih tail)
        intro u m
        obtain ⟨w,a,rfl⟩ := List.mem_map.mp m
        exact before w.time (List.mem_map.mpr ⟨w,(List.mem_filter.mp a).1,rfl⟩)
      exact ih tail

private theorem first {x : Wire} {xs} (h : Ordered (stamps (x::xs)))
    (d : Many.Distinct (stamps (x::xs))) (w) (m : w∈x::xs) :
    w=x ∨ x.time.earlier w.time=true := by
  cases h with
  | cons b _ =>
    cases d with
    | cons fresh _ =>
      rcases List.mem_cons.mp m with e|i
      · exact .inl e
      have t : w.time∈stamps xs := List.mem_map.mpr ⟨w,i,rfl⟩
      have ne : x.time≠w.time := fun e => fresh (e.symm ▸ t)
      exact .inr ((Bool.or_eq_true ..).mp (b _ t) |>.resolve_left
        (fun e => ne ((beq_iff_eq ..).mp e)))

private theorem identical {xs ys : List Wire}
    (a : Ordered (stamps xs)) (b : Ordered (stamps ys))
    (c : Many.Distinct (stamps xs)) (d : Many.Distinct (stamps ys))
    (same : ∀ w, w∈xs ↔ w∈ys) : xs=ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => cases (same y).mpr (.head _)
  | cons x xs ih =>
    cases ys with
    | nil => cases (same x).mp (.head _)
    | cons y ys =>
      have eq : x=y := by
        rcases first b d x ((same _).mp (.head _)) with e|p
        · exact e
        rcases first a c y ((same _).mpr (.head _)) with e|q
        · exact e.symm
        simp only [Moment.before_iff] at p q
        omega
      subst y
      cases a with | cons _ ax =>
        cases b with | cons _ bys =>
          cases c with | cons cx dx =>
            cases d with | cons cy dy =>
              congr 1
              apply ih ax bys dx dy
              intro w
              by_cases h : w=x
              · subst w
                exact iff_of_false (fun m => cx (List.mem_map.mpr ⟨x,m,rfl⟩))
                  (fun m => cy (List.mem_map.mpr ⟨x,m,rfl⟩))
              simpa [h] using same w



def safe (n : Nat) (xs : List Wire) :=
  decide (value allIn xs ≤ n) || Many.distinct (stamps xs)

theorem safe_iff (n xs) : safe n xs=true ↔
    value allIn xs ≤ n ∨ Many.Distinct (stamps xs) := by
  simp [safe,Many.distinct_iff]

theorem stable {xs ys : List Wire} (o : Ordered (stamps xs)) (p : Within xs ys)
    (pool : Portion.Pick) (n) (s : safe n (xs.filter pool)=true) (f : Portion.Pick) :
    Portion.amount f allIn n (xs.filter pool)=Portion.amount f allIn n (ys.filter pool) := by
  have k := p.perm.filter pool
  rcases (safe_iff ..).mp s with le|d
  · rw [noExcess le,noExcess (show value allIn (ys.filter pool) ≤ n by
      rw [←sameValue k]; exact le),sameValue k]
  have b : Ordered (stamps ys) := p.same ▸ o
  have dy := (Many.distinct_iff ..).mp
    (((k.map Item.time).distinct).mp ((Many.distinct_iff ..).mpr d))
  rw [identical (suborder o pool) (suborder b pool) d dy k.mem]




def link (xs : List Wire) (e : Key × Key) :=
  xs.any fun x => x.uid==e.1 && xs.any fun y => y.uid==e.2 && x.time.earlier y.time

def Prior (xs : List Wire) (e : Key × Key) :=
  ∃ x∈xs, x.uid=e.1 ∧ ∃ y∈xs, y.uid=e.2 ∧ x.time.earlier y.time=true

theorem link_iff (xs e) : link xs e=true ↔ Prior xs e := by
  simp [link,Prior,List.any_eq_true]

theorem causal {xs ys} (p : Within xs ys) (e) : Prior xs e ↔ Prior ys e := by
  simp only [Prior,p.perm.mem]

theorem noReplay {xs ys : List Wire} (p : Within xs ys)
    (d : Many.Distinct (xs.map Item.uid)) {before w tail}
    (h : ys=before++w::tail) (u : Wire) (m : u∈tail) : w.uid≠u.uid := by
  have k := (Many.distinct_iff ..).mp
    ((p.perm.map Item.uid).distinct.mp ((Many.distinct_iff ..).mpr d))
  rw [h] at k
  clear h p d
  induction before with
  | nil =>
    cases k with
    | cons fresh _ => exact fun e => fresh (List.mem_map.mpr ⟨u,m,e.symm⟩)
  | cons a as ih => cases k with | cons _ rest => exact ih rest

end Dogma.Plural.HolderCoincidence
