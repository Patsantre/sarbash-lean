import Dogma.BankMediumChannel




set_option autoImplicit false

namespace Dogma.Guarantee.BankMedium.Practice
open Revision.Relay


def inGroup : Method → Bool
  | .signed _ => true
  | .message _ => false

theorem group_iff (m : Method) : inGroup m = true ↔
    m = .signed .directly ∨ m = .signed .viaPrincipal := by
  cases m with
  | signed v => cases v <;> simp [inGroup]
  | message v => simp [inGroup]



def mostOftenScope (q : Method → Bool) :=
  q (.signed .directly) && q (.signed .viaPrincipal) &&
  !q (.message .directly) && !q (.message .viaPrincipal)

theorem scope_iff (q) : mostOftenScope q = true ↔ ∀ m, q m = inGroup m := by
  simp [mostOftenScope]
  constructor
  · rintro ⟨⟨⟨hd, hp⟩, hu⟩, hw⟩ m
    cases m with
    | signed v => cases v <;> assumption
    | message v => cases v <;> assumption
  · intro h
    simp [h, inGroup]

theorem attribution :
    mostOftenScope inGroup = true ∧
    (∀ v, mostOftenScope (· == .signed v) = false) ∧
    mostOftenScope (fun m => !inGroup m) = false := by
  refine ⟨rfl, ?_, rfl⟩
  intro v
  cases v <;> rfl


theorem instance_iff (x t) :
    (signedRoute x t).isSome = true ↔ Signed x t .directly ∨ Signed x t .viaPrincipal := by
  rw [Option.isSome_iff_exists]
  simp only [signed_iff]
  constructor
  · rintro ⟨v, h⟩
    cases v
    · exact .inr h
    · exact .inl h
  · rintro (h | h) <;> exact ⟨_, h⟩

theorem confirmed_group_iff (x t a) :
    (confirm x t a).any inGroup = true ↔
    (Signed x t .directly ∨ Signed x t .viaPrincipal) ∧ Attested x := by
  have hit : ∀ w : Option Method, w.any inGroup = true ↔
      w = some (.signed .directly) ∨ w = some (.signed .viaPrincipal) := by
    intro w
    cases w <;> simp [Option.any, group_iff]
  rw [hit, confirm_iff, confirm_iff, Confirmed, Confirmed, or_and_right]



structure Observation where
  file : File
  cut : Moment
  checks : Checks

def observed (o : Observation) := confirm o.file o.cut o.checks

def count (p : Method → Bool) (s : List Observation) :=
  (s.filter (fun o => (observed o).any p)).length

theorem pooled (s : List Observation) :
    count inGroup s =
      count (· == .signed .directly) s + count (· == .signed .viaPrincipal) s := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    unfold count at ih ⊢
    simp only [List.filter_cons]
    cases h : observed x with
    | none => exact ih
    | some m =>
      cases m with
      | message v => exact ih
      | signed v => cases v <;> simp [Option.any, inGroup] at ih ⊢ <;> omega



def rank (s : List Observation) : Option Ordering :=
  if !s.isEmpty && s.all (fun o => (observed o).isSome) then
    some (Ord.compare (count inGroup s) (count (fun m => !inGroup m) s))
  else none

def Classified (s : List Observation) :=
  s ≠ [] ∧ ∀ o ∈ s, ∃ m, Confirmed o.file o.cut o.checks m

theorem rank_iff (s r) : rank s = some r ↔ Classified s ∧
    Ord.compare (count inGroup s) (count (fun m => !inGroup m) s) = r := by
  have ok : (!s.isEmpty && s.all (fun o => (observed o).isSome)) = true ↔ Classified s := by
    have ne : (!s.isEmpty) = true ↔ s ≠ [] := by cases s <;> simp [List.isEmpty]
    simp only [Bool.and_eq_true, ne, List.all_eq_true, Option.isSome_iff_exists,
      observed, confirm_iff, Classified]
  simp [rank, ok]



theorem opposite_ranks (o d p u w : Observation) (m : Method) (i j : Revision.Delivery)
    (ho : observed o = some m)
    (hd : observed d = some (.signed .directly))
    (hp : observed p = some (.signed .viaPrincipal))
    (hu : observed u = some (.message i)) (hw : observed w = some (.message j)) :
    rank [o,d,p] = some .gt ∧ rank [o,u,w] = some .lt := by
  cases m <;> simp [rank, count, List.isEmpty, List.filter_cons, ho, hd, hp, hu, hw,
    Option.any, inGroup] <;> decide



theorem no_inference (o d p u w : Observation) (m : Method) (i j : Revision.Delivery)
    (ho : observed o = some m)
    (hd : observed d = some (.signed .directly))
    (hp : observed p = some (.signed .viaPrincipal))
    (hu : observed u = some (.message i)) (hw : observed w = some (.message j)) :
    ¬ ∃ predict : Observation → Ordering,
      ∀ y z r, rank [o,y,z] = some r → predict o = r := by
  obtain ⟨h, k⟩ := opposite_ranks o d p u w m i j ho hd hp hu hw
  rintro ⟨predict, correct⟩
  have bad := (correct d p .gt h).symm.trans (correct u w .lt k)
  cases bad

end Dogma.Guarantee.BankMedium.Practice
