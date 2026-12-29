import Dogma.PieceOrderEntries




set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Amount.PieceOrder.Repeat
open Components MixedPayment

def takeLot (s : Parts) (e : Lot) := min e.cap (value s e.kind)
def reserve (s : Parts) (e : Lot) := sub s (item e.kind (takeLot s e))

def trim : List Lot → Parts → List Lot
  | [],_ => []
  | e::es,s => ⟨e.kind,takeLot s e⟩ :: trim es (reserve s e)


inductive Ordered : List Lot → Parts → List Lot → Prop
  | empty s : Ordered [] s []
  | more {e : Lot} {es s p xs} :
      p ≤ e.cap → p ≤ value s e.kind → (p=e.cap ∨ p=value s e.kind) →
      Ordered es (sub s (item e.kind p)) xs → Ordered (e::es) s (⟨e.kind,p⟩::xs)

theorem trim_iff (es s xs) : trim es s=xs ↔ Ordered es s xs := by
  constructor
  · rintro rfl
    induction es generalizing s with
    | nil => exact .empty _
    | cons e es ih =>
      rw [trim]
      refine .more (Nat.min_le_left ..) (Nat.min_le_right ..) ?_ (ih _)
      unfold takeLot
      omega
  intro h
  induction h with
  | empty => rfl
  | @more e es s p xs a b c _ ih =>
    have m : takeLot s e=p := by unfold takeLot; omega
    simp [trim,reserve,m,ih]

theorem everyLine (es s i) :
    value (total (trim es s)) i=min (value (total es) i) (value s i) := by
  induction es generalizing s with
  | nil => simp [trim,total]
  | cons a xs ih =>
    simp only [trim,total,addValue,itemValue,ih,reserve,subValue,takeLot]
    by_cases k : i=a.kind
    · subst i
      simp only [if_true]
      omega
    · simp [k]

theorem allRemaining (es s) (h : Within s (total es)) : total (trim es s)=s := by
  apply byLine
  intro i
  rw [everyLine,Nat.min_eq_right ((within_iff ..).mp h i)]

theorem first (es) : trim es (total es)=es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have m : takeLot (total (e::es)) e=e.cap := by
      simp [takeLot,total]
      omega
    have n : reserve (total (e::es)) e=total es := by
      unfold reserve
      rw [m,total]
      apply byLine
      intro i
      simp only [subValue,addValue]
      omega
    rw [trim,m,n,ih]

theorem count (es s) (h : Within s (total es)) : size (trim es s)=s.total := by
  rw [←sumAll,allRemaining es s h]

def allocation (es s n) := atAmount (trim es s) n
def remainder (es s n) := sub s (allocation es s n)
def Article (es : List Lot) (s : Parts) (n : Nat) (x t : Parts) :=
  ∃ xs, Ordered es s xs ∧ Funded xs n x ∧ add x t=s

theorem article_iff (es s n x t) (h : Within s (total es)) :
    Article es s n x t ↔ n≤s.total ∧ allocation es s n=x ∧ remainder es s n=t := by
  constructor
  · rintro ⟨xs,e,w,v⟩
    obtain rfl := (trim_iff ..).mpr e
    obtain ⟨a,rfl⟩ := (funded_iff ..).mp w
    rw [count es s h] at a
    refine ⟨a,rfl,byLine ?_⟩
    intro i
    have q := congrArg (fun b => value b i) v
    simp only [remainder,allocation,subValue,addValue] at q ⊢
    omega
  · rintro ⟨a,rfl,rfl⟩
    rw [← count es s h] at a
    refine ⟨_,(trim_iff ..).mp rfl,fills _ _ a,?_⟩
    have e := exhausted _ _ a
    unfold leaves at e
    rw [allRemaining es s h] at e
    exact e
end Dogma.Amount.PieceOrder.Repeat
