import Dogma.DefenceExcessProof



set_option autoImplicit false
namespace Dogma.Personal.Alert.AfterPayment.Fraction.Parallel
open Arrangement Arrangement.Source Portion
open Transfer.SuretyOutcome (Cover Joint)
abbrev Cash := List (Item Delivery)

def ordered : Cash → Bool
  | [] => true
  | a::xs => (xs.all fun y => a.uid != y.uid && a.time.through y.time) && ordered xs

inductive Ordered : Cash → Prop
  | nil : Ordered []
  | cons {a xs} : Ordered xs →
      (∀ y ∈ xs, a.uid ≠ y.uid ∧ a.time.through y.time = true) → Ordered (a::xs)

theorem order_iff (xs) : ordered xs = true ↔ Ordered xs := by
  induction xs with
  | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
  | cons a xs ih =>
    simp only [ordered,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,ih]
    exact ⟨fun g => .cons g.2 g.1,by intro g; cases g; exact ⟨by assumption,by assumption⟩⟩

theorem oldOrder {xs : Cash} (h : Trace.Admissible xs) : Ordered xs := by
  induction h with
  | nil => exact .nil
  | cons a xs _ m ih =>
    refine .cons ih (fun y u => ⟨(m y u).1,?_⟩)
    have p := (m y u).2
    rw [Moment.through_iff]
    omega

def atClaim (t : Moment) : Cash → List Cash
  | [] => [[]]
  | e :: es =>
    let xs := atClaim t es
    xs.map (List.cons e) ++ if e.time = t then xs else []

inductive CutAt (t : Moment) : Cash → Cash → Prop
  | nil : CutAt t [] []
  | here {e es ys} : CutAt t es ys → CutAt t (e::es) (e::ys)
  | later {e es ys} : e.time = t → CutAt t es ys → CutAt t (e::es) ys

theorem earlier_iff (t es ys) : ys ∈ atClaim t es ↔ CutAt t es ys := by
  induction es generalizing ys with
  | nil =>
    simp only [atClaim,List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨by rintro rfl; exact .nil,by intro u; cases u; rfl⟩
  | cons e es ih =>
    rw [atClaim,Joint.append,List.mem_map]
    constructor
    · rintro (⟨z,m,rfl⟩|m)
      · exact .here ((ih _).mp m)
      · split at m
        · exact .later (by assumption) ((ih _).mp m)
        · contradiction
    intro q
    cases q with
    | here q => exact .inl ⟨_,(ih _).mpr q,rfl⟩
    | later h q => exact .inr (by rw [if_pos h]; exact (ih _).mpr q)

theorem allPaid (t xs) : CutAt t xs xs := by
  induction xs with
  | nil => exact .nil
  | cons e es ih => exact .here ih

theorem noTie {t es ys} (a : CutAt t es ys) (p : ∀ x ∈ es, x.time ≠ t) : es = ys := by
  induction a with
  | nil => rfl
  | @here e es ys _ ih =>
    rw [ih (fun x m => p x (List.mem_cons_of_mem _ m))]
  | @later e es ys u _ _ => exact (p e (by simp) u).elim

theorem lower {t es ys} (k : CutAt t es ys) (b : Bond) : volume b t ys ≤ volume b t es := by
  induction k with
  | nil => exact Nat.le_refl _
  | here _ ih => rw [volume,volume]; exact Nat.add_le_add_left ih _
  | later _ _ ih => rw [volume]; omega

def matchesBook (a : Joint) (h : History) (r : Item Bond) (p : Dossier) (b : Bond) :=
  ordered (seen p r) && ((seen p r).all fun e =>
    b.direct e && a.actual.time.earlier e.time && e.uid != r.uid &&
    decide (e.uid ∉ a.actual.uid :: (serials h.raw ++ a.previous.map Item.uid)))

def Checked (a : Joint) (h : History) (r : Item Bond) (p : Dossier) (b : Bond) :=
  Ordered (seen p r) ∧
  (∀ e ∈ seen p r, Qualifies b e ∧ a.actual.time.earlier e.time = true ∧
    e.uid ≠ r.uid ∧ e.uid ∉ a.actual.uid :: (serials h.raw ++ a.previous.map Item.uid))

theorem matches_iff (a h r p b) : matchesBook a h r p b = true ↔ Checked a h r p b := by
  simp only [matchesBook,Checked,order_iff,Bool.and_eq_true,List.all_eq_true,direct_iff,
    bne_iff_ne,decide_eq_true_eq,and_assoc]

end Dogma.Personal.Alert.AfterPayment.Fraction.Parallel
